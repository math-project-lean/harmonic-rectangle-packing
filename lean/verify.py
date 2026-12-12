"""Reproducible entry points for the proof and its distinct trust levels."""
from __future__ import annotations
import argparse,json,subprocess,sys
from task import here, tmp, env, build, depfile
from audit import oid, order, digest, snapshot

# This is the pre-existing definition, deliberately outside the new HR namespace.
original='3338f3f495990a62c0afe4a8ab9c75be8d27937d354b9206395c411419247699'
def cmd(*args):
    print('>', ' '.join(args),flush=True)
    subprocess.run([sys.executable,'-B',*args],cwd=here,check=True)

def matching_release():
    """Use hashes instead of ZIP timestamps to recognise prebuilt proof objects."""
    record=here/'receipts'/'Solved.json'
    if not record.is_file():return False
    mods=order('HR.Solved')
    if not all(oid(m).is_file() for m in mods):return False
    original_counts=json.loads(record.read_text(encoding='utf-8'))['modules']
    return snapshot(mods)==original_counts

def math():
    done=set()
    # Do not rebuild a verified module merely because a ZIP extractor reset its mtime.
    targets=[] if matching_release() else ['HR.Conclusion','HR.Geometry','HR.Runtime']
    for m in targets:build(m,done)
    cmd('audit.py','HR.Conclusion')
    cmd('audit.py','HR.Geometry')

def verify_replay_record():
    path=tmp/'native'/'evaluation.json'
    if not path.is_file():path=here/'receipts'/'evaluation.json'
    if not path.is_file():raise SystemExit('Missing finite evaluation record')
    r=json.loads(path.read_text(encoding='utf-8'))
    if r['exit']!=0 or r['output']!=digest(oid('HR.Evaluated')) or r['source']!=digest(depfile('HR.Evaluated')):
        raise SystemExit('Finite evaluation record mismatch')
    for name, hashes in r['inputs']['modules'].items():
        if hashes['source']!=digest(depfile(name)) or hashes['olean']!=digest(oid(name)):
            raise SystemExit('Different executable input: '+name)
    if set(r['inputs']['modules'])!=set(order('HR.Runtime')):
        raise SystemExit('Wrong executable dependency closure')
    print('Finite proof object and all its inputs match the native evaluation record.',flush=True)

def check_full():
    mods=order('HR.Solved')
    for m in mods:
        if not oid(m).is_file():raise SystemExit('Missing object for '+m+'. Use verify.py build in a source directory.')
    verified=matching_release()
    external_record=here/'receipts'/'Solved.json'
    if external_record.is_file() and not verified:
        if not (tmp/'native'/'evaluation.json').is_file():
            raise SystemExit('Bundled proof objects or sources differ from the release record.')
        # A genuinely new local build may differ in its object representation.
        prior=json.loads(external_record.read_text(encoding='utf-8'))['modules']
        if set(prior)!=set(mods) or any(digest(depfile(m))!=prior[m]['source'] for m in mods):
            raise SystemExit('Proof source differs from the released version.')
    if verified:print('All released module sources and objects match.',flush=True)
    verify_replay_record()
    cmd('audit.py','HR.Solved')

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('mode',choices=['math','check','build','data','observe'])
    args=p.parse_args()
    if digest(here/'HarmonicPacking.lean')!=original:
        raise SystemExit('HarmonicPacking.lean differs from the original definition file.')
    print(subprocess.check_output(['lean','--version'],cwd=here,env=env).decode().strip())
    if args.mode=='data':
        cmd('make_trace.py')
    elif args.mode=='math':
        math()
    elif args.mode=='check':
        check_full()
    elif args.mode=='observe':
        cmd('observe.py','--build','--run')
    elif args.mode=='build':
        if matching_release():
            check_full()
            return
        if not oid('HR.Evaluated').exists():
            cmd('evaluate.py','build','--lto','prove')
        verify_replay_record()
        # Restrict the slow calculation to its sole invocation above.
        done={'HR.Evaluated'}
        build('HR.Solved',done)
        check_full()

if __name__=='__main__': main()
