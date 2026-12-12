"""Reproduce the reciprocal rectangle proof checks. Python >= 3.11."""
import argparse
import hashlib
import json
import lzma
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

sys.dont_write_bytecode = True
if not __debug__:
    raise RuntimeError("Use Python without -O.")
from certificate import check, sha256
from bounds import verify

SRC = Path(__file__).resolve().parent
PROBLEM = SRC.parents[1]
CERT = PROBLEM / 'certificates' / 'round20'
REF = CERT / 'result.json'
LEDGER = 'b90c4a091615dca786d1feead11879afc428634c3280264fcd30a2495afbf5af'


def digest_stream(f):
    h = hashlib.sha256()
    for block in iter(lambda: f.read(2**20), b''):
        h.update(block)
    return h.hexdigest()


def check_ledger(folder):
    if (folder / 'bins.tsv').exists():
        with (folder / 'bins.tsv').open('rb') as f:
            got = digest_stream(f)
    else:
        with lzma.open(folder / 'bins.tsv.xz', 'rb') as f:
            got = digest_stream(f)
    if got != LEDGER:
        raise ValueError(f'Unexpected SHA256 for bins.tsv: {got}')
    result = check(folder)
    ref = json.loads(REF.read_text(encoding='ascii'))
    for d in (ref, result):
        del d['presentation_only']
    assert ref == result, 'Different exact interface data'
    print(f"Exact ledger and interface verified for {result['tiles_placed']:,} labels.")
    print('Peak load window ends at', result['maximum_window_end'])
    print('Ledger SHA256', got)


def prepare_replay(compiler):
    exe = shutil.which(compiler)
    if not exe:
        raise RuntimeError('Full replay requires a C++20 compiler with unsigned __int128.')
    scratch = PROBLEM / 'temp' / 'round_20'
    scratch.mkdir(parents=True, exist_ok=True)
    work = Path(tempfile.mkdtemp(prefix='replay_', dir=scratch))
    print('Working directory', work, flush=True)
    verifier = work / ('check.exe' if os.name == 'nt' else 'check')
    env = os.environ.copy()
    for key in ['TMP', 'TEMP', 'TMPDIR']:
        env[key] = str(work)
    # Passing ASCII source names also works when a compiler cannot decode
    # an absolute path to a project with a Korean directory name.
    shutil.copyfile(SRC / 'check.cpp', work / 'check.cpp')
    shutil.copyfile(SRC / 'make_seed.py', work / 'make_seed.py')

    def call(*args):
        subprocess.run([str(a) for a in args], check=True, cwd=work, env=env)

    call(sys.executable, '-B', 'make_seed.py')
    for name in ['seed.txt', 'cuts.txt', 'coeff.txt']:
        assert sha256(work/name) == sha256(CERT/name)
    call(exe, '-O3', '-std=c++20', '-Wall', '-Wextra', 'check.cpp', '-o', verifier.name)
    return work, verifier, env


def run_full(compiler):
    work, verifier, env = prepare_replay(compiler)
    subprocess.run([str(verifier)], check=True, cwd=work, env=env)
    check_ledger(work)
    print('Full geometric replay passed.')


if __name__ == '__main__':
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--full', action='store_true', help='Compile and replay the full prefix')
    ap.add_argument('--compiler', default='g++', help='C++ compiler, default g++')
    a = ap.parse_args()
    print('Exact scalar inequalities:', len(verify()))
    check_ledger(CERT)
    if a.full:
        run_full(a.compiler)
    else:
        print('Quick checks passed. Use --full to regenerate the geometry.')
