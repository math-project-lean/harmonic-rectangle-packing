"""Quick offline checks for the published sources and reference records (Python 3.11+).

This validates stored evidence. It does not run Lean or rebuild the large geometry.
"""
from contextlib import redirect_stdout
from hashlib import file_digest
from io import StringIO
import json
from pathlib import Path
import re
import subprocess
import sys
import tomllib

ROOT = Path(__file__).resolve().parent
LEAN = ROOT / "lean"
RECORDS = LEAN / "receipts"
PURE = ROOT / "pure30"


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def sha(path):
    with path.open("rb") as stream:
        return file_digest(stream, "sha256").hexdigest()


def read_json(path):
    return json.loads(path.read_text(encoding="utf-8"))


def source(module):
    return LEAN.joinpath(*module.split(".")).with_suffix(".lean")


def closure(module):
    seen = set()

    def walk(name):
        if name in seen:
            return
        seen.add(name)
        text = source(name).read_text(encoding="utf-8")
        for dep in re.findall(r"^\s*(?:(?:public|meta)\s+)*import\s+([A-Za-z0-9_.]+)", text, re.M):
            if source(dep).is_file():
                walk(dep)

    walk(module)
    return seen


def integrity():
    entries = {}
    for line in (ROOT / "SHA256SUMS.txt").read_text(encoding="ascii").splitlines():
        value, name = line.split("  ", 1)
        p = (ROOT / name).resolve()
        require(p.is_relative_to(ROOT) and name not in entries, "Invalid manifest entry")
        require(p.is_file() and sha(p) == value, f"Missing or changed file: {name}")
        entries[name] = value
    required = {"lean/HR/Solved.lean", "output/pdf/packing_en.pdf", "pure30/receipts/Answer.lean",
                "pure30/receipts/replay.json", "pure30/verify_inputs.py", "pure30/reconstruct.py",
                "pure30/evidence.sha256", "lean/P30/Audit.lean", "lean/P30/Angle.lean"}
    require(required <= entries.keys(), "Incomplete distribution manifest")
    config = tomllib.loads((ROOT / "lakefile.toml").read_text(encoding="utf-8"))
    manifest = read_json(ROOT / "lake-manifest.json")
    pin = next(p for p in manifest["packages"] if p["name"] == "mathlib")["rev"]
    versions = (RECORDS / "lean-version.txt").read_text(encoding="utf-8").splitlines()
    version = (ROOT / "lean-toolchain").read_text().strip().split(":v")[-1]
    require(config["name"] == manifest["name"] and pin == config["require"][0]["rev"]
            and (LEAN / "lean-toolchain").read_text(encoding="utf-8-sig").strip()
            == (ROOT / "lean-toolchain").read_text(encoding="utf-8-sig").strip()
            and versions[1] == "Mathlib " + pin and "version " + version + "," in versions[0],
            "Toolchain or library revision mismatch")
    print(f"SHA-256 matched for {len(entries)} files. Lean {version}, Mathlib {pin}.", flush=True)
    return pin


def pure_records(pin):
    """Check the archived results without requiring the 48 generated files or any objects."""
    sys.path.insert(0, str(PURE))
    try:
        import audit
    finally:
        sys.path.pop(0)
    records = PURE / "receipts"
    report = read_json(records / "run.json")
    groups = report["groups"]
    units = report["modules"]
    require(report["tool"]["expected_mathlib"] == report["tool"]["observed_mathlib"] == pin
            and audit.build.COMMIT in report["tool"]["version"], "Pure Lean toolchain mismatch")
    require(report["cold"] and report["within_1800"] and report["seconds"] <= 1800
            and len(groups) == 54 and set(groups) == set(units) == set(report["parents"])
            and groups["P30Answer"] == ["P30.Evidence.Answer"], "Incomplete pure Lean build")
    needed = {"P30Answer"}
    for name in reversed(groups):
        require(name in needed and units[name]["exit"] == 0 and "error" not in units[name],
                f"Unexpected or failed unit {name}")
        for parent in report["parents"][name]:
            require(units[parent]["end"] <= units[name]["start"], f"Late parent of {name}")
            needed.add(parent)
    sources = [item for group in groups.values() for item in group]
    require(len(sources) == len(set(sources)) == 167 and
            {audit.layout.path(n) for n in sources} ==
            {ROOT / p for p in report["inputs"] if p.endswith(".lean")}, "Wrong source set")
    require(not {"HR.Solved", "HR.Evaluated"}.intersection(sources), "Mixed proof paths")
    require(sha(records / "Answer.lean") == report["inputs"]["lean/P30/Evidence/Answer.lean"],
            "Final source snapshot differs from the build input")
    log = records / "P30Answer.log"
    require(sha(log) == units["P30Answer"]["log"], "Unexpected pure Lean theorem log")
    audit.build.validate_output("P30Answer", log.read_text(encoding="utf-8"))
    for mode in ("inspect", "replay"):
        record = read_json(records / (mode + ".json"))
        log = records / (mode + ".log")
        require(record["mode"] == mode and record["exit"] == 0
                and record["run"] == sha(records / "run.json") and record["log"] == sha(log)
                and record["script"] == sha(PURE / "audit.py")
                and record["checker"] == sha(LEAN / "P30/Audit.lean"),
                f"Stored pure Lean {mode} record mismatch")
        audit.checked_angle(records, report, record["angle"])
        with redirect_stdout(StringIO()):
            audit.check_log(log, [*groups, "P30Angle"], mode == "replay")
    print("Matched the pure Lean build, final source, axioms and 55-unit inspection and replay records.",
          flush=True)


def proof_records():
    solved = read_json(RECORDS / "Solved.json")["modules"]
    require(len(solved) == 86, "Unexpected module count")
    for tag in ["Conclusion", "Geometry", "Solved"]:
        record = read_json(RECORDS / (tag + ".json"))
        modules = record["modules"]
        require(record["target"] == "HR." + tag and set(modules) == closure(record["target"]),
                f"Dependency mismatch for {tag}")
        require(("HR.Evaluated" in modules) == record["native"] == (tag == "Solved"),
                f"Evaluation scope mismatch for {tag}")
        for mod, entry in modules.items():
            require(entry == solved[mod] and sha(source(mod)) == entry["source"],
                    f"Source or reference object mismatch for {mod}")
        for tool, expected in record["tools"].items():
            require(sha(LEAN / tool) == expected, f"Audit tool mismatch for {tool}")
        for check in ["axioms", "kernel"]:
            data = RECORDS / (tag + "-" + check + ".txt")
            require(record[check]["exit"] == 0 and sha(data) == record[check]["hash"]
                    and check.upper() + " PASS" in data.read_text(encoding="utf-8"),
                    f"Stored audit mismatch for {tag} {check}")
    ev = read_json(RECORDS / "evaluation.json")
    obs = read_json(RECORDS / "observation-build.json")
    inputs = ev["inputs"]
    require(ev["exit"] == 0 and sha(RECORDS / "proof.log") == ev["log"]
            and ev["source"] == solved["HR.Evaluated"]["source"]
            and ev["output"] == solved["HR.Evaluated"]["object"],
            "Finite proof record mismatch")
    require(set(inputs["modules"]) == closure("HR.Runtime")
            and set(obs) - {"executable"} == closure("Runner"), "Program inputs differ")
    common = set(inputs["modules"]) & set(obs)
    require(len(common) == 8 and obs["Runner"]["source"] == sha(source("Runner")),
            "Observation driver mismatch")
    for mod, item in inputs["modules"].items():
        require(item["source"] == solved[mod]["source"] and item["olean"] == solved[mod]["object"],
                f"Evaluation input mismatch for {mod}")
        if mod in common:
            require(obs[mod] == dict(item, C=inputs["generatedC"][mod]),
                    f"Compiled program mismatch for {mod}")
    print("Matched 86 Lean sources to the reference audit and linked the two run records.", flush=True)


def run(*args):
    subprocess.run([sys.executable, "-B", *args], cwd=ROOT, check=True)


if __name__ == "__main__":
    require(__debug__, "Use Python without -O.")
    pin = integrity()
    run("-X", "utf8", "pure30/verify_inputs.py")
    pure_records(pin)
    proof_records()
    run("lean/make_trace.py")
    run("lean/compare.py", "--recorded")
    run("verification/round20/run.py")
    print("Offline checks passed. See README.md for the pure Lean build and optional replay.")
