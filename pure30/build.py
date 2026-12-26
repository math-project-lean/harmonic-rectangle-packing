"""Cold build of the packing proof. Standard Python 3.11+ and the Lean CLI only.

The build starts with no local olean search path except its own empty directory.
Inputs are actual Lean modules. layout.py groups the smaller imports for speed.
All data are embedded in Lean syntax. Hashes here only identify the run.
"""
import time
T0 = time.monotonic()
UTC0 = time.time()

import argparse
import concurrent.futures as cf
import ctypes
import datetime as dt
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

import layout
from layout import HERE, ROOT, LEAN

TOOL = "leanprover/lean4:v4.35.0-rc3"
COMMIT = "470d5ce1400764999581fd26d5d72b00d990b0f4"
MATHLIB = "c55e6e786f49471c72fbddbec5415808896aec1e"
LIBS = ("mathlib", "batteries", "Qq", "aesop", "proofwidgets", "plausible",
        "LeanSearchClient", "importGraph")
TARGETS = ("HarmonicPacking.unit_square_packing", "HarmonicPacking.one_based_packing")
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
TEMP = ROOT / "temp" / "pure30"
GROUPS = dict(layout.GROUPS)


def now():
    return dt.datetime.now(dt.timezone.utc).isoformat(timespec="milliseconds")


def elapsed():
    return round(time.monotonic() - T0, 3)


def save(file, data):
    file.write_text(json.dumps(data, indent=2, ensure_ascii=False) + "\n", encoding="utf8", newline="\n")


def digest(path):
    with path.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def hash_inputs(names):
    return {str(f.relative_to(ROOT).as_posix()): digest(f) for f in names}


def check_data():
    files = sorted(layout.DATA.glob("*.lean"))
    allowed = bytes(range(48, 112))
    payloads = 0
    size = 0
    for f in files:
        size += f.stat().st_size
        with f.open("rb") as stream:
            for line in stream:
                i = line.find(b'% r"')
                if i != -1:
                    j = line.rfind(b'"')
                    if j <= i+3 or line[i+4:j].translate(None, allowed):
                        raise ValueError("unexpected encoded character in " + f.name)
                    line = line[:i+4] + line[j:]
                    payloads += 1
                if re.search(rb"\b(?:sorry|admit|axiom|unsafe|native_decide|native_decode|IO|run_cmd|ofReduceBool|ofReduceNat)\b", line):
                    raise ValueError("unexpected token in " + f.name)
    return dict(files=len(files), bytes=size, literals=payloads)


def free_memory():
    """System headroom in MiB (commit, physical)."""
    if os.name == "nt":
        from ctypes.wintypes import DWORD
        class Perf(ctypes.Structure):
            _fields_ = ([("cb", DWORD)] +
                        [(n, ctypes.c_size_t) for n in "total limit peak ram free sys k kp kn page".split()] +
                        [(n, DWORD) for n in ["handles", "processes", "threads"]])
        x = Perf()
        if not ctypes.windll.psapi.GetPerformanceInfo(ctypes.byref(x), ctypes.sizeof(x)):
            raise OSError("GetPerformanceInfo")
        return ((x.limit - x.total) * x.page >> 20, x.free * x.page >> 20)
    if Path("/proc/meminfo").is_file():
        mem = {l.split()[0]: int(l.split()[1]) for l in Path("/proc/meminfo").read_text().splitlines()}
        ram = mem["MemAvailable:"] // 1024
        return (ram + mem["SwapFree:"] // 1024, ram)
    return (10**6, 10**6)


def add_options(parser):
    parser.add_argument("--lean", type=Path, help="Pinned Lean executable")
    parser.add_argument("--packages", type=Path, default=ROOT.parents[1]/".lake"/"packages",
                        help="Lake packages containing built mathlib and its dependencies")


def environment(args, work):
    if (LEAN / "lean-toolchain").read_text("utf-8-sig").strip() != TOOL:
        raise ValueError("unexpected lean-toolchain")
    elan = Path(os.environ.get("ELAN_HOME", str(Path.home()/".elan")))
    exe = args.lean or (elan / "toolchains" / TOOL.replace("/", "--").replace(":", "---") /
                       "bin" / ("lean.exe" if os.name == "nt" else "lean"))
    if not exe.is_file():
        if args.lean or not shutil.which("lean"):
            raise FileNotFoundError(str(exe))
        exe = Path(shutil.which("lean"))
    exe = str(exe.absolute())
    pkgs = args.packages.resolve()
    roots = [pkgs / name / ".lake/build/lib/lean" for name in LIBS]
    roots = [r for r in roots if r.is_dir()]
    if not roots or not (roots[0] / "Mathlib/Tactic.olean").is_file():
        raise FileNotFoundError("Built Mathlib required. Supply --packages if needed.")
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [work/"obj", *roots])),
               TMP=str(work), TEMP=str(work), TMPDIR=str(work), PYTHONUTF8="1")
    ver = subprocess.check_output([exe, "--version"], env=env, cwd=LEAN).decode().strip()
    if COMMIT not in ver:
        raise ValueError("unexpected Lean version " + ver)
    observed = None
    if (pkgs/"mathlib"/".git").exists() and shutil.which("git"):
        git = subprocess.run(["git", "-C", str(pkgs/"mathlib"), "rev-parse", "HEAD"],
                             env=env, cwd=LEAN, capture_output=True)
        if git.returncode == 0:
            observed = git.stdout.decode().strip()
            if observed != MATHLIB:
                raise ValueError("unexpected Mathlib checkout " + observed)
    return exe, env, dict(version=ver, expected_mathlib=MATHLIB, observed_mathlib=observed,
                          packages=[r.parents[3].name for r in roots],
                          mathlib_tactic_olean=digest(roots[0]/"Mathlib/Tactic.olean"))


def validate_output(name, text):
    if "sorryAx" in text or "uses " + chr(96) + "sorry" in text or "error:" in text:
        raise ValueError("diagnostic in " + name)
    if name == "P30Answer":
        for th in TARGETS:
            m = re.search("'" + re.escape(th) + r"' depends on axioms: \[([^\]]*)\]", text)
            if not m or set(m[1].split(", ")) != AXIOMS:
                raise ValueError("bad or absent axiom report for " + th)


def compile_one(work, exe, env, name, threads):
    start = elapsed()
    log = work / "logs" / (name+".log")
    source = work/"src"/(name+".lean")
    obj = work/"obj"/(name+".olean")
    cmd = [exe, "-s65536", f"-j{threads}", "-R", str(source.parent),
           "-o", str(obj), str(source)]
    with log.open("wb") as f:
        proc = subprocess.run(cmd, cwd=LEAN, env=dict(env, LEAN_NUM_THREADS=str(threads)),
                              stdout=f, stderr=subprocess.STDOUT)
    end = elapsed()
    text = log.read_text(encoding="utf8", errors="replace")
    data = dict(start=start, end=end, seconds=round(end-start, 3), threads=threads,
                exit=proc.returncode, source=digest(source), log=digest(log))
    if proc.returncode or not obj.is_file():
        data["error"] = "compilation failed"
    else:
        try:
            validate_output(name, text)
            data.update(object=digest(obj), bytes=obj.stat().st_size)
        except ValueError as e:
            data["error"] = str(e)
    return data


def priority(m):
    # Release the shared matrices and the branch for extension early.
    p = {"P30Core": 900, "P30Net0": 850, "P30Checks": 840,
         "P30Net4": 830, "P30Net5": 820, "P30Net2": 810, "P30Maps": 800,
         "P30Round": 790, "P30Tail": 780, "P30Start": 770, "P30Logic": 760}
    if m.startswith("P30Net") and "_" in m:
        return 815 if m.startswith("P30Net0_") else 805
    if m.startswith("P30Packs"):
        n = int(m[8:])
        return 650 if n < 132 else (590 if n < 243 else (530 if n < 410 else 300))
    return p.get(m, 560 if "Credit" in m else 430)


def schedule(work, exe, env, info, limit):
    modules = info["modules"]
    graph = info["parents"]
    pending = sorted(graph, key=priority, reverse=True)
    active, done = {}, set()
    least = free_memory()
    def report(*msg):
        s = f"{elapsed():8.2f}s " + " ".join(map(str, msg))
        with (work/"events.log").open("a", encoding="utf-8") as f:
            print(s, file=f)
        print(s, flush=True)
    report("begin", len(pending), "workers", limit, "free MiB", least)
    with cf.ThreadPoolExecutor(limit) as pool:
        while pending or active:
            ready = [m for m in pending if done.issuperset(graph[m])]
            while len(active) < limit and ready:
                m = ready[0]
                free = free_memory()
                if active and (free[0] < (8800 if m=="P30Logic" else 6800) or free[1] < 3600):
                    break
                ready.pop(0)
                pending.remove(m)
                threads = 4 if m == "P30Core" else (3 if m in GROUPS else 2)
                report("start", m, "free MiB", free)
                active[pool.submit(compile_one, work, exe, env, m, threads)] = m
                if len(active) < limit and ready:
                    time.sleep(1.5)
            if not active:
                raise RuntimeError("no schedulable modules " + str(pending))
            for future in cf.wait(active, timeout=1, return_when=cf.FIRST_COMPLETED).done:
                name = active.pop(future)
                item = future.result()
                modules[name] = item
                report("finish", name, item["seconds"], "exit", item["exit"],
                       "remaining", len(pending)+len(active))
                save(work/"run.json", info)
                if "error" in item:
                    log = (work/"logs"/(name+".log")).read_text(encoding="utf8", errors="replace")
                    report(item["error"], log[:1400])
                    raise RuntimeError("failed " + name)
                done.add(name)
            least = tuple(map(min, zip(least, free_memory())))
    info["min_free_mib"] = dict(commit=least[0], ram=least[1])


def main():
    p = argparse.ArgumentParser(description=__doc__)
    add_options(p)
    p.add_argument("--jobs", type=int, default=5)
    args = p.parse_args()
    if not 1 <= args.jobs <= 16:
        p.error("choose 1 through 16 workers")
    stamp = dt.datetime.now(dt.timezone.utc).strftime("%Y%m%dT%H%M%S%fZ")
    work = TEMP / stamp
    work.mkdir(parents=True, exist_ok=False)
    for name in ("src", "obj", "logs"):
        (work/name).mkdir()
    print("Fresh proof directory", work.relative_to(ROOT), flush=True)
    exe, env, tool = environment(args, work)
    files, graph, refs = layout.sources(work/"src")
    inputs = [layout.path(n) for members in files.values() for n in members]
    inputs += [HERE/"build.py", HERE/"layout.py", LEAN/"lean-toolchain"]
    start = dt.datetime.fromtimestamp(UTC0, dt.timezone.utc).isoformat(timespec="milliseconds")
    info = dict(start_utc=start, run=stamp, jobs=args.jobs, tool=tool, cold=True,
                inputs=hash_inputs(inputs), groups=files, parents=graph, external=refs, modules={})
    with cf.ThreadPoolExecutor(1) as pool:
        data = pool.submit(check_data)
        schedule(work, exe, env, info, args.jobs)
        info["evidence"] = data.result()
    if info["inputs"] != hash_inputs(inputs):
        raise RuntimeError("source changed during build")
    info.update(seconds=elapsed(), finish_utc=now())
    info["within_1800"] = info["seconds"] <= 1800
    save(work/"run.json", info)
    print((work/"logs"/"P30Answer.log").read_text(encoding="utf8").strip())
    print("COLD BUILD PASS", info["seconds"], "s", "within 1800 s", info["within_1800"])
    if not info["within_1800"]:
        return 2
    return 0


if __name__ == "__main__":
    sys.exit(main())

