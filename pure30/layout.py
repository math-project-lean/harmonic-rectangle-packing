"""Group the local Lean files for fewer import passes. Run from build.py.

Contents of sections are verbatim, except for removing imports and informational
#check / #print commands. Each source gets a section to delimit opens and options.
Private names in HR.First must be compiled in a separate unit from HR.RoundingSecond.
"""
from pathlib import Path
from functools import lru_cache
import re
import shutil

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
LEAN = ROOT / "lean"
DATA = LEAN / "P30" / "Evidence"
MATH = ("Mathlib.", "Init.", "Lean.", "Std.")
IMPORT = re.compile(r"^import ([a-zA-Z0-9_.]+)[ \t]*$", re.M)
INFO = re.compile(r"^#(?:print axioms|check) [^\n]+$", re.M)
OPEN = re.compile(r"^(?:noncomputable )?(?:namespace|section)(?:\s|$)")
CLOSE = re.compile(r"^end(?:\s|$)")
GROUPS = [
    ("P30Core", ["P30.Binary"]),
    ("P30Checks", ["P30.Sent", "P30.CheckSlice", "P30.CheckPanels",
                   "P30.CheckLine", "P30.CheckWaste"]),
    ("P30Start", ["P30.Anchors"]),
    ("P30Round", ["HR.First", "HR.EndAverageBatch"]),
    ("P30Tail", ["HR.RoundingBook", "HR.Physical"]),
    ("P30Logic", ["P30.Assembly", "HR.Geometry"]),
]


def external(name):
    return name.startswith(MATH) or name in {"Std", "Lean", "Init"}


def path(name):
    if name == "Interior":
        return ROOT / "pure" / "Interior.lean"
    return LEAN / (name.replace(".", "/") + ".lean")


@lru_cache(None)
def source(name):
    return path(name).read_text(encoding="utf-8-sig")


def imports(name):
    if name.startswith("P30.Evidence."):
        names = []
        with path(name).open("rb") as f:
            for line in f:
                if not line.startswith(b"import "):
                    break
                names.append(line[7:].strip().decode("ascii"))
        return names
    return IMPORT.findall(source(name))


def copy_evidence(module, destination, header):
    # Keep the large string literals as bytes. Only the import paths change.
    with path(module).open("rb") as src, destination.open("wb") as out:
        out.write(header.encode("utf8"))
        for line in src:
            if not line.startswith(b"import "):
                out.write(line)
                break
        shutil.copyfileobj(src, out, length=4*1024*1024)


def fragment(name):
    s = INFO.sub("", IMPORT.sub("", source(name))).strip()
    if re.search(r"^(?:import|module|prelude)\b", s, re.M):
        raise ValueError("unexpected import syntax in " + name)
    depth = sum(bool(OPEN.match(ln)) - bool(CLOSE.match(ln)) for ln in s.splitlines())
    if depth not in (0, 1) or (depth and "noncomputable section" not in s):
        raise ValueError("unexpected scopes in " + name)
    return f"\n-- {name}\nsection\n{s}\n" + "end\n" * (depth + 1)


def sources(dest, stages=GROUPS, with_data=True):
    dest.mkdir(parents=True, exist_ok=True)
    owner, files, graph, refs = {}, {}, {}, {}

    def add(unit, entries, simple=False):
        body, needed, externals = [], [], []

        def visit(name):
            if external(name):
                if name not in externals:
                    externals.append(name)
                return
            if name in owner:
                p = owner[name]
                if p != unit and p not in needed:
                    needed.append(p)
                return
            if name in {"HR.Solved", "HR.Evaluated", "HR.Conclusion"}:
                raise ValueError("old evaluation path " + name)
            for dep in imports(name):
                visit(dep)
            body.append(name)
            owner[name] = unit

        for name in entries:
            visit(name)
        if not body or (simple and body != entries):
            raise ValueError((unit, body, entries))
        content = "".join("import " + n + "\n" for n in externals + needed)
        if simple:
            copy_evidence(entries[0], dest / (unit + ".lean"), content)
            files[unit], graph[unit], refs[unit] = body, needed, externals
            return
        content += "".join(fragment(m) for m in body)
        for token in ("sorry", "admit", "native_decide", "native_decode",
                      "unsafe", "sorryAx", "ofReduceBool", "ofReduceNat"):
            if re.search(r"\b" + token + r"\b", content):
                raise ValueError(f"unexpected token {token} in {unit}")
        if re.search(r"^\s*(?:private\s+)?axiom[s]?\b", content, re.M):
            raise ValueError("unexpected axiom in " + unit)
        if "IO." in content or "@[extern" in content:
            raise ValueError("unexpected I/O in " + unit)
        file = dest / (unit + ".lean")
        file.write_text(content, encoding="utf-8", newline="\n")
        files[unit], graph[unit], refs[unit] = body, needed, externals

    for unit, roots in stages:
        add(unit, roots)
    if with_data:
        def data(name):
            if name in owner:
                return
            if not name.startswith("P30.Evidence."):
                raise ValueError("unbundled source " + name)
            for dep in imports(name):
                data(dep)
            add("P30" + name.split(".")[-1], [name], simple=True)
        data("P30.Evidence.Answer")
    return files, graph, refs

