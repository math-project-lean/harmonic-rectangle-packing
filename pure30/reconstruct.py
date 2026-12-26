"""Optional offline reconstruction of the large, self-contained Lean sources.

The proof itself runs without this program. For a compact archive only, supply
Python, NumPy and g++ (C++20, __int128). All producer output stays below temp/.
No claim depends on the implementation or reliability of the producer.
"""
from datetime import datetime, timezone
from pathlib import Path
import hashlib
import json
import os
import shutil
import subprocess
import sys
import time

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
SEARCH = HERE / "search"
FINAL = ROOT / "lean/P30/Evidence"
MANIFEST = HERE / "evidence.sha256"


def digest(f):
    with f.open("rb") as src:
        return hashlib.file_digest(src, "sha256").hexdigest()


def main():
    stamp = datetime.now(timezone.utc).strftime("%Y%m%dT%H%M%S%fZ")
    temp = ROOT / "temp" / "pure30" / ("numbers-" + stamp)
    temp.mkdir(exist_ok=False, parents=True)
    env = dict(os.environ, TMP=str(temp), TEMP=str(temp), TMPDIR=str(temp),
               PYTHONUTF8="1", PYTHONDONTWRITEBYTECODE="1", OPENBLAS_NUM_THREADS="1")
    started = time.monotonic()
    phases = []
    print("Offline conversion", temp.relative_to(ROOT), flush=True)

    def call(label, cmd):
        print(label, flush=True)
        begin = time.monotonic()
        log = temp/(label+".log")
        with log.open("wb") as out:
            p = subprocess.run(cmd, cwd=temp, env=env, stdout=out, stderr=subprocess.STDOUT)
        if p.returncode:
            print(log.read_text("utf8", errors="replace")[-1400:])
            raise RuntimeError(f"producer error {label} ({p.returncode})")
        sec = round(time.monotonic()-begin, 3)
        phases.append(dict(name=label, seconds=sec))
        print("ok", label, sec, "s", flush=True)

    py = [sys.executable, "-B", "-X", "utf8"]
    for src in SEARCH.iterdir():
        if src.is_file() and src.suffix in {".txt", ".hpp", ".cpp", ".py"}:
            shutil.copyfile(src, temp/src.name)
    proof = temp / "proof"
    for name in ("raw", "channels"):
        (proof/name).mkdir(parents=True)
    for name in ("head", "emit", "leaves", "net"):
        call("compile-"+name, ["g++", "-O3", "-std=c++20", "-o", name+".exe", name+".cpp"])
    call("head", [temp/"head.exe", "94"])
    call("emit", [temp/"emit.exe", "emit", ".00055", "1.12", ".725", ".29", ".0035",
                  "520", "1.55", "1", "0", "0", "1"])
    for name in ("grids", "panels", "binjet"):
        call(name, [*py, name+".py"])
    call("leaves", [temp/"leaves.exe", "proof", "8192"])
    call("rollout", [*py, "rollout.py", "proof"])
    for k in ("0", "2", "4", "5"):
        call("net"+k, [temp/"net.exe", k, "proof"])

    for f in (HERE/"tables").glob("*.txt"):
        if (proof/f.name).read_text("utf8").splitlines() != f.read_text("utf8").splitlines():
            raise ValueError("table mismatch " + f.name)
    src = temp / "Evidence"
    call("encode", [*py, HERE/"emit_lean.py", proof/"raw", src])
    expected = {n: h for h, n in (line.split("  ") for line in MANIFEST.read_text("utf8").splitlines())}

    def verify(d):
        if {p.name for p in d.glob("*.lean")} != set(expected):
            raise ValueError("wrong file list")
        for name, h in expected.items():
            if digest(d/name) != h:
                raise ValueError("incorrect Lean source " + name)
    verify(src)
    if not FINAL.exists():
        if not src.resolve().is_relative_to(temp.resolve()) or not FINAL.resolve().is_relative_to(ROOT):
            raise ValueError("unexpected destination")
        src.rename(FINAL)
        print("Restored", FINAL.relative_to(ROOT))
    else:
        verify(FINAL)
        print("Verified identical reconstruction, kept original files")
    sec = round(time.monotonic()-started, 3)
    result = dict(manifest=digest(MANIFEST), files=len(expected), phases=phases, seconds=sec)
    (temp/"result.json").write_text(json.dumps(result, indent=2)+"\n", "utf8")
    print("OFFLINE MATCH", len(expected), "Lean sources", sec, "s", flush=True)


if __name__ == "__main__":
    main()

