"""Optional read-only witness checks, using only the Python standard library.

The default mode also works in the compact kit before reconstruction. --decode
reads the actual Lean source literals, independently reverses the encoding and
checks all the raw hashes and the integer sliding-window calculation. Neither
mode builds objects or substitutes for the proof checked by the Lean kernel.
"""
import argparse
import hashlib
import json
from pathlib import Path
import re
import struct

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
DATA = ROOT / "lean/P30/Evidence"
Q = 1 << 80
J = 45000
MASS = (Q >> 33) * J**3


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha(path):
    with path.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def manifest(name):
    result = {}
    for line in (HERE/name).read_text("utf8").splitlines():
        h, key = line.split("  ")
        require(re.fullmatch("[0-9a-f]{64}", h) and key not in result, name)
        result[key] = h
    return result


def rows(name):
    return [s.split() for s in (HERE/"tables"/(name+".txt")).read_text("utf8").splitlines()]


def tables():
    blocks = [list(map(int, row)) for row in rows("blocks")]
    roll = [list(map(int, row)) for row in rows("roll")]
    (count, end), steps = roll[0], roll[1:]
    require(len(blocks) == 412 and len(steps) == 44 and count == 360448, "table dimensions")
    require(steps == [[j, J+8192*j, 8192] for j in range(44)], "window ranges")
    subtotal = [[i, 0, 0, 0] for i in range(len(blocks))]
    for i, j, _, _, r, s, *_ in rows("jobs"):
        require(0 <= int(i) < len(blocks), "block ID")
        z = subtotal[int(i)]
        require(int(j) == z[1], "job order")
        z[1] += 1
        z[2] += int(r)
        z[3] += int(s)
    require(subtotal == [b[:4] for b in blocks], "job subtotals")
    r, s = (sum(b[k] for b in blocks) for k in (2, 3))
    require(r == 11501026269814135103393 and s == 4630001049854449620516, "exactTotals")
    require(0 <= 100*r <= Q and 0 <= 1000*s <= 6*Q, "R or S budget")
    print(f"{len(blocks)} blocks, R = {r}/2^80, S = {s}/2^80")
    sizes = {}
    names = {"inlet"} | {f"L{i}" for i in range(len(blocks))} | {f"W{i}" for i, _, _ in steps}
    for k in (0, 2, 4, 5):
        header, *lines = rows("net"+str(k))
        h, w = map(int, header[1:])
        require(len(lines) == h+w, f"net{k} dimensions")
        left, right = lines[:h], lines[h:]
        a, b = (sum(int(row[1]) for row in part) for part in (left, right))
        require(a == b, f"net{k} counts")
        print(f"net{k} {h} x {w}, {a} records on each side")
        for lane, side in [(k, left)] + ([(k+1, right)] if k < 4 else []):
            entries = [(f"{lane}_{i}", z[4+lane]) for i, z in enumerate(blocks) if z[4+lane]]
            if lane < 4:
                entries.append((f"{lane}_-1", 1888 if lane == 1 else 1))
            else:
                entries.extend((f"{lane}_{-1-i}", n) for i, _, n in steps)
            require(entries == [(key, int(n)) for key, n, _ in side], f"lane {lane} layout")
        names.update(f"B{k}_{i}" for i in range(h))
        for key, n, depth in lines:
            if int(depth):
                sizes["C"+key] = 16*((int(n)+3)//4)
            if key.startswith("G"):
                sizes[key] = 16*int(n)
    return names | set(sizes), sizes, end


def unpack(data, size):
    """Invert three streams of low bits and one stream of upper bits."""
    m = ((size+23)//24)*8
    require(len(data) == 4*m, "wrong encoded size")
    # Each digit is a byte in [48,111]. Subtracting the bias cannot borrow.
    require(not data.translate(None, bytes(range(48, 112))), "invalid digit")
    values = int.from_bytes(data, "little") - int.from_bytes(b"0"*(4*m), "little")
    limb = (1 << (8*m))-1
    hi = values >> (24*m)
    mask = int.from_bytes(b"\x03"*m, "little")
    plain = bytearray()
    for i in range(3):
        part = ((values >> (8*m*i)) & limb) | (((hi >> (2*i)) & mask) << 6)
        plain.extend(part.to_bytes(m, "little"))
    require(not any(plain[size:]), "nonzero padding")
    return plain[:size]


def raw_name(name):
    if name == "entryNums":
        return "inlet"
    for prefix, raw in (("cell", "B"), ("mask", "C"), ("dataD", "W"), ("a", "L"), ("G", "G")):
        if name.startswith(prefix):
            return raw+name[len(prefix):].replace("x", "-")
    raise ValueError("unknown literal name " + name)


def decode(key, text, sizes):
    if key in sizes:
        return unpack(text, sizes[key]), []
    parts = key.startswith("B")
    columns = 2 if key.startswith("B0_") else 1
    offset = 0
    raw = bytearray()
    windows = []

    def header():
        nonlocal offset
        digits = text[offset:offset+8]
        require(len(digits) == 8 and digits.isdigit(), "length in "+key)
        offset += 8
        n = int(digits)
        raw.extend(struct.pack("<Q", n))
        return n

    count = header()
    require(0 < count <= len(text)//8, "empty or truncated table")
    for _ in range(count):
        if parts:
            header()
        size = header() * (16 if parts else 8)
        length = ((size+23)//24)*32
        for _ in range(columns):
            plain = unpack(text[offset:offset+length], size)
            offset += length
            raw.extend(plain)
            if key.startswith("W"):
                require(size % 16 == 0, "window alignment")
                windows.append([lo+(hi << 64) for lo, hi in struct.iter_unpack("<QQ", plain)])
    require(offset == len(text), "trailing data in "+key)
    return raw, windows


def check_windows(decks, end):
    def jet(x, j):
        require(x >> 127 == 1 and x % (1 << 19) == j, "subtotal marker")
        return (x >> 19) % (1 << 28), (x >> 47) % (1 << 41), (x >> 88) % (1 << 39)

    def state(x):
        return x % (1 << 34), (x >> 34) % (1 << 49), x >> 83

    peak, peak_at, overlap = -1, None, None
    for idx in range(44):
        pos, neg, st, levels = decks[f"W{idx}"]
        require([len(pos), len(neg), len(st), len(levels)] == [8192, 8192, 8208, 8192], "deck size")
        require(st[:16] == overlap if idx else st[0] == 0, "state boundary")
        overlap = st[-16:]
        for i, level in enumerate(levels):
            j = J + idx*8192 + i
            u, k, c = state(st[i])
            pu, pk, pc = jet(pos[i], j)
            nu, nk, nc = jet(neg[i], j)
            require(state(st[i+1]) == (u+pu-nu, k+pk-nk, c+pc-nc), "cumulative state")
            _, k16, c16 = state(st[i+16])
            lo, hi = MASS // j**3, MASS // (j+16)**3
            require(level == lo + (hi << 48), "height bounds")
            cost = (((u+k16-k) << 36) + c*(lo+1) - c16*hi)*(j+15)
            require(0 <= 100*cost <= 4176*Q, f"load at {j}")
            if cost > peak:
                peak, peak_at = cost, j
    require(overlap == [end]*16 and state(end)[::2] == (0, 0), "nonzero tail")
    print(f"360448 starts and terminal state checked, peak bound {peak}/(48*2^80) at {peak_at}")


def literals(expected, hashes, sizes, end):
    files = {f.name: f for f in DATA.glob("*.lean")}
    require(set(files) == set(expected), "missing or extra sources, restore the kit first")
    seen, windows = set(), {}
    total = 0
    for index, name in enumerate(sorted(files), start=1):
        h = hashlib.sha256()
        with files[name].open("rb") as f:
            for line in f:
                h.update(line)
                start = line.find(b'% r"')
                if start < 0:
                    continue
                key = raw_name(line[:start].split()[2].decode("ascii"))
                require(key in hashes and key not in seen, "unexpected or repeated "+key)
                stop = line.rfind(b'"')
                raw, deck = decode(key, line[start+4:stop], sizes)
                require(hashlib.sha256(raw).hexdigest() == hashes[key], "wrong decoded bytes "+key)
                total += len(raw)
                seen.add(key)
                if deck:
                    windows[key] = deck
        require(h.hexdigest() == expected[name], "changed Lean file "+name)
        if index % 12 == 0:
            print(f"Read {index} files, {len(seen)} literals", flush=True)
    require(seen == set(hashes), "missing literal")
    print(f"{len(seen)} decoded inputs, {total} bytes match the raw manifest")
    check_windows(windows, end)


def check_small_files(report, provenance):
    rec = HERE / "receipts"
    require(sha(rec/"run.json") == provenance["run"], "build receipt")
    trial = provenance["reconstruction"]
    require(sha(rec/"reconstruction.json") == trial["receipt"], "reconstruction receipt")
    prefix = "lean/P30/Evidence/"
    files = {p: h for p, h in report["inputs"].items() if not p.startswith(prefix)}
    # Generator code is present in the kit and absent from the Lean-only zip.
    kit = (HERE/"reconstruct.py").is_file() or not DATA.is_dir()
    for path, digest in trial["inputs"].items():
        if kit or path.startswith("pure30/tables/") or path.endswith(".sha256"):
            files[path] = digest
    for path, digest in files.items():
        f = (ROOT/path).resolve()
        require(f.is_relative_to(ROOT) and sha(f) == digest, "changed file "+path)
    print(f"{len(files)} small source and manifest hashes match")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--decode", action="store_true", help="also read the 6.14 GB of Lean input")
    args = parser.parse_args()
    report = json.loads((HERE/"receipts/run.json").read_text("utf8"))
    regen = json.loads((HERE/"receipts/reconstruction.json").read_text("utf8"))
    provenance = json.loads((HERE/"receipts/provenance.json").read_text("utf8"))
    check_small_files(report, provenance)
    evidence, raw = manifest("evidence.sha256"), manifest("raw.sha256")
    prefix = "lean/P30/Evidence/"
    require(evidence == {k[len(prefix):]: v for k, v in report["inputs"].items()
                         if k.startswith(prefix)}, "witness hashes do not match the build")
    require(sha(HERE/"evidence.sha256") == regen["manifest"], "reconstruction manifest")
    require(len(evidence) == regen["files"] == report["evidence"]["files"], "source count")
    require(len(raw) == report["evidence"]["literals"], "table count")
    names, sizes, end = tables()
    require(names == set(raw), "raw manifest keys")
    if args.decode:
        literals(evidence, raw, sizes, end)
    else:
        print("Small sources, manifests and counts match. Large literals were not read.")
    print("Input checks only. No Lean build or kernel replay.")


if __name__ == "__main__":
    main()
