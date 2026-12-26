"""Offline conversion of candidate numbers to ordinary Lean raw strings.

This file is not run during a build. A source generated this way is self-contained.
"""
from pathlib import Path
import hashlib
import re
import struct


def encode(data):
    # Three padded little-endian limbs. Low 6 bits and interleaved high 2 bits.
    m = 8*((len(data)+23)//24)
    if not m:
        return b""
    a, b, c = (int.from_bytes(data[i*m:(i+1)*m], "little") for i in range(3))
    mask = ((1 << (8*m))-1)//255
    lo, hi, bias = mask*63, mask*192, mask*48
    t = bias + (((a & hi) >> 6) | ((b & hi) >> 4) | ((c & hi) >> 2))
    return b"".join(((z & lo) + bias).to_bytes(m, "little") for z in (a, b, c)) + t.to_bytes(m, "little")


def encode_file(data, name):
    if name[0] not in "LWB" and name != "inlet":
        return encode(data)
    parts = name[0] == "B"
    cols = 2 if name.startswith("B0_") else 1
    start = 0
    dest = bytearray()

    def word():
        nonlocal start
        n = struct.unpack_from("<Q", data, start)[0]
        start += 8
        if n >= 10**8:
            raise ValueError("length overflow")
        dest.extend(f"{n:08d}".encode())
        return n

    for _ in range(word()):
        if parts:
            word()
        size = word() * (16 if parts else 8)
        for _ in range(cols):
            dest.extend(encode(data[start:start+size]))
            start += size
    if start != len(data):
        raise ValueError("size mismatch for " + name)
    return dest


class Supply:
    def __init__(self, directory, manifest):
        self.directory = Path(directory)
        self.digests = {n: h for h, n in
                        (line.split("  ") for line in Path(manifest).read_text("utf8").splitlines())}
        self.seen = set()

    def write(self, f, template):
        # Every item is a literal term, never text to be parsed as commands.
        start = 0
        with f.open("wb") as out:
            for m in re.finditer(r'"@([a-zA-Z0-9_-]+)"', template):
                n = m[1]
                b = (self.directory/n).read_bytes()
                if hashlib.sha256(b).hexdigest() != self.digests[n]:
                    raise ValueError("wrong input " + n)
                self.seen.add(n)
                out.write(template[start:m.start()].encode("utf8"))
                out.write(b'r"')
                out.write(encode_file(b, n))
                out.write(b'"')
                start = m.end()
            out.write(template[start:].encode("utf8"))

    def verify(self):
        if self.seen != set(self.digests):
            raise ValueError("incomplete input list")
        print(len(self.seen), "inputs embedded")

