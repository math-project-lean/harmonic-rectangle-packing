"""Validate a saved run. Optional independent replay using Lean.Replay."""
import argparse
from collections import Counter
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time

import build
from build import LEAN, ROOT, HERE, TEMP, digest, hash_inputs, now, save
import layout

ANGLE = LEAN / "P30/Angle.lean"
ANGLE_THM = "Mathoverflow34145.rectangles_pack_unit_square"
CHECKER = LEAN / "P30/Audit.lean"
RECEIPTS = HERE / "receipts"


def require(ok, message):
    if not ok:
        raise ValueError(message)


def check_report(at, data=True):
    report = json.loads((at/"run.json").read_text("utf-8"))
    names, groups, parents = report["modules"], report["groups"], report["parents"]
    require(set(names) == set(groups) == set(parents), "incomplete build")
    require(report["cold"] and report["within_1800"] and report["seconds"] <= 1800,
            "no qualifying timing")
    require(report["tool"]["expected_mathlib"] == build.MATHLIB, "Mathlib pin changed")
    require(report["tool"]["observed_mathlib"] in (None, build.MATHLIB), "unexpected checkout")
    require(build.COMMIT in report["tool"]["version"], "unexpected Lean")
    for p, h in report["inputs"].items():
        path = (ROOT/p).resolve()
        require(path.is_relative_to(ROOT) and digest(path) == h, "changed input " + p)
    if data:
        require(build.check_data() == report["evidence"], "incorrect data files")
    require(groups["P30Answer"] == ["P30.Evidence.Answer"], "wrong root")
    need = {"P30Answer"}
    for m in reversed(groups):
        require(m in need, "unreachable unit " + m)
        for n in parents[m]:
            require(names[n]["end"] <= names[m]["start"], "premature import " + m)
            need.add(n)
        require(names[m]["exit"] == 0 and "error" not in names[m], "failed module " + m)
    require(need == set(names), "unknown external project unit")
    sources = [m for ls in groups.values() for m in ls]
    require(all(n == 1 for n in Counter(sources).values()), "duplicate source")
    require(set(map(layout.path, sources)) == {ROOT/p for p in report["inputs"] if p.endswith(".lean")},
            "incomplete source list")
    print("Build receipt", len(sources), "local sources", len(groups), "units",
          report["seconds"], "s", report["evidence"]["literals"], "embedded inputs", flush=True)
    return report


def check_objects(work, report):
    objs = work/"obj"
    require(set(p.stem for p in objs.glob("*.olean")) == set(report["groups"]), "unexpected objects")
    for n, meta in report["modules"].items():
        for k, sub, ext in [("source", "src", ".lean"), ("object", "obj", ".olean"),
                            ("log", "logs", ".log")]:
            f = work/sub/(n+ext)
            require(digest(f) == meta[k], "changed " + k + " for " + n)
        text = (work/"logs"/(n+".log")).read_text("utf-8", errors="replace")
        build.validate_output(n, text)


def checked_angle(at, report, entry):
    log = at/"P30Angle.log"
    require(digest(ANGLE) == entry["original"], "changed angle source")
    require(digest(log) == entry["log"] and entry["exit"] == 0, "incorrect angle log")
    text = log.read_text("utf8")
    m = re.search("'" + re.escape(ANGLE_THM) + r"' depends on axioms: \[([^\]]*)\]", text)
    require(m and set(m[1].split(", ")) == build.AXIOMS, "unexpected angle axioms")
    require(entry["parent"] == report["modules"]["P30Answer"]["object"], "wrong angle parent")


def angle_consumer(work, report, exe, env):
    # Independent further use of the already-built conclusion. The bodies of
    # seven definitions and the comparison lemma come from PackingBridge.
    area = work / "angle"
    meta = area/"angle.json"
    src = area/"src"/"P30Angle.lean"
    obj = area/"obj"/"P30Angle.olean"
    if not meta.is_file():
        for sub in ("src", "obj", "logs"):
            (area/sub).mkdir(exist_ok=True, parents=True)
        original = ANGLE.read_text("utf8")
        require(original.startswith("import P30.Evidence.Answer\n"), "wrong import")
        src.write_text(original.replace("import P30.Evidence.Answer\n", "import P30Answer\n", 1),
                       encoding="utf8", newline="\n")
        entry = build.compile_one(area, exe, env, "P30Angle", 2)
        if "error" in entry:
            print((area/"logs"/"P30Angle.log").read_text("utf8")[-1200:])
            raise ValueError("angle compilation failed")
        entry["parent"] = report["modules"]["P30Answer"]["object"]
        entry["original"] = digest(ANGLE)
        checked_angle(area/"logs", report, entry)
        save(meta, entry)
    entry = json.loads(meta.read_text("utf8"))
    checked_angle(area/"logs", report, entry)
    require(digest(src) == entry["source"] and digest(obj) == entry["object"], "angle changed")
    require({x.name for x in (area/"obj").iterdir()} == {obj.name}, "unexpected angle object")
    print("Additional configuration theorem", entry["seconds"], "s", flush=True)
    return entry


def check_log(log, groups, replay):
    text = log.read_text("utf-8")
    require(("KERNEL PASS" if replay else "INSPECTION PASS") in text, "no success marker")
    require("LOCAL_AXIOMS 0" in text and "TYPE_AND_VALUE_CLOSURE" in text, "missing closure")
    for th in [*build.TARGETS, ANGLE_THM]:
        require("TYPE " + th + " : " in text, "missing type " + th)
    require(re.findall(r"^ok (\S+) ", text, re.M) == list(groups), "incomplete module list")
    if replay:
        got = re.findall(r"^replayed (\S+) ", text, re.M)
        require(Counter(got) == Counter(groups), "did not replay every module exactly once")
        if "REPLAY GRAPH" in text:
            require(f"ALL {len(groups)-2} PARENT SIGNATURES AND VALUES MATCH" in text,
                    "missing parent comparison")
    for line in text.splitlines():
        if line.startswith(("TYPE ", "DECLARATIONS ", "REACHABLE ", "KERNEL PASS", "INSPECTION PASS")):
            print(line)


def audit(args, work):
    start = time.monotonic()
    report = check_report(work)
    mode = args.mode
    log = work/(mode+".log")
    exe, env, tool = build.environment(args, work)
    require(tool == report["tool"], "use the same toolchain and packages")
    check_objects(work, report)
    angle = angle_consumer(work, report, exe, env)
    groups = [*report["groups"], "P30Angle"]
    env["LEAN_PATH"] = str(work/"angle/obj") + os.pathsep + env["LEAN_PATH"]
    record = dict(mode=mode, start_utc=now(), script=digest(Path(__file__)), angle=angle,
                  checker=digest(CHECKER), run=digest(work/"run.json"))
    cmd = [exe, "-j5" if mode == "replay" else "-j2", "-s65536",
           "--run", "P30/Audit.lean", mode, *groups]
    print("Checking", mode, work.name, "log", log.relative_to(ROOT), flush=True)
    with log.open("xb") as f:
        p = subprocess.run(cmd, cwd=LEAN, env=env, stdout=f, stderr=subprocess.STDOUT)
    if p.returncode:
        print(log.read_text("utf8", errors="replace")[-1800:])
        return 1
    check_log(log, groups, mode in {"replay", "serial"})
    check_objects(work, report)
    require(digest(work/"angle/obj/P30Angle.olean") == angle["object"], "angle object changed")
    require(record["checker"] == digest(CHECKER) and record["run"] == digest(work/"run.json"),
            "inputs changed during audit")
    record.update(finish_utc=now(), exit=p.returncode, seconds=round(time.monotonic()-start, 3),
                  log=digest(log))
    save(work/(mode+".json"), record)
    print("Separate", mode, "including source and object hashes", record["seconds"], "s")
    return 0


def recorded():
    report = check_report(RECEIPTS)
    answer = RECEIPTS/"P30Answer.log"
    require(digest(answer) == report["modules"]["P30Answer"]["log"], "bad final log")
    build.validate_output("P30Answer", answer.read_text("utf-8"))
    record = json.loads((RECEIPTS/"replay.json").read_text("utf8"))
    require(record["run"] == digest(RECEIPTS/"run.json"), "changed build report")
    require(record["mode"] == "replay" and record["exit"] == 0, "replay not successful")
    require(record["checker"] == digest(CHECKER), "changed checker")
    require(record["script"] == digest(Path(__file__)), "changed audit driver")
    log = RECEIPTS/"replay.log"
    require(record["log"] == digest(log), "changed kernel log")
    checked_angle(RECEIPTS, report, record["angle"])
    check_log(log, [*report["groups"], "P30Angle"], True)
    print("Recorded hashes and markers match. No fresh compilation or replay.")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("mode", choices=("recorded", "replay", "serial", "inspect"))
    p.add_argument("run", nargs="?", help="the timestamp under temp/pure30")
    build.add_options(p)
    args = p.parse_args()
    if args.mode == "recorded":
        recorded()
        return 0
    if not args.run or not re.fullmatch(r"\d+T\d+Z", args.run):
        p.error("supply a run timestamp")
    return audit(args, TEMP/args.run)


if __name__ == "__main__":
    sys.exit(main())

