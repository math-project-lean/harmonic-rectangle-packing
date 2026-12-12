"""Lean check helper. Writes only below this problem. Python 3.11+."""
import os,sys,re,subprocess,tempfile,time,hashlib,shutil
from pathlib import Path
from contextlib import contextmanager
here=Path(__file__).resolve().parent
out=here/'build'
tmp=here.parent/'temp'/'lean20'
packages=here.parent/'.lake'/'packages'
for f in (out,tmp): f.mkdir(exist_ok=True,parents=True)
roots=[p/'.lake'/'build'/'lib'/'lean' for p in packages.iterdir()] if packages.exists() else []
env=os.environ.copy()
env['LEAN_PATH']=os.pathsep.join(map(str,[out]+[r for r in roots if r.is_dir()]+([env['LEAN_PATH']] if env.get('LEAN_PATH') else [])))
env['LEAN_NUM_THREADS']='2'
env['PYTHONUTF8']='1'
if sys.stdout.encoding.lower()!='utf-8': sys.stdout.reconfigure(encoding='utf-8')

@contextmanager
def slot():
    if os.name=='nt':
        import msvcrt
        while True:
            for k in range(4):
                f=(tmp/f'lock{k}').open('a+b')
                try:
                    f.seek(0)
                    msvcrt.locking(f.fileno(),msvcrt.LK_NBLCK,1)
                except OSError:
                    f.close()
                    continue
                try: yield k
                finally: f.close()
                return
            time.sleep(.65)
    else: yield 0

def probe(source,emit=True,options=()):
    src=Path(source)
    if src.suffix!='.lean':src=Path(source.replace('.','/')+'.lean')
    file=(here/src).resolve()
    if not file.is_relative_to(here.parent):raise ValueError(str(src))
    if not file.is_file():raise FileNotFoundError(str(file))
    rel=os.path.relpath(file,here)
    if emit and not file.is_relative_to(here):emit=False
    argv=['lean','-j2','-s65536']+list(options)
    if emit:
        target=(out/rel).with_suffix('.olean')
        target.parent.mkdir(parents=True,exist_ok=True)
        argv+=['-o',os.path.relpath(target,here)]
    argv+=[rel]
    with slot() as k:
        scratch=tmp/f'tmp{k}'
        scratch.mkdir(exist_ok=True)
        ex=dict(env,TMP=str(scratch),TEMP=str(scratch),TMPDIR=str(scratch))
        t=time.monotonic()
        r=subprocess.run(argv,cwd=here,env=ex,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        txt=r.stdout.decode('utf-8','replace')
        if txt: print(txt.rstrip())
        print(f'{rel}  Lean exit={r.returncode}  seconds={time.monotonic()-t:.1f}',flush=True)
        return r.returncode or int("declaration uses " in txt and "sorry" in txt)

def depfile(m):return here/(m.replace('.','/')+'.lean')
def build(m,done,force=False):
    if m in done:return
    src=depfile(m)
    if not src.is_file():raise FileNotFoundError(src)
    done.add(m)
    dest=(out/src.relative_to(here)).with_suffix('.olean')
    imports=re.findall(r'^\s*(?:public\s+)?import\s+([a-zA-Z0-9_.]+)',src.read_text(encoding='utf-8'),re.MULTILINE)
    imports=[x for x in imports if depfile(x).exists()]
    for d in imports:build(d,done,force)
    times=[src.stat().st_mtime_ns]+[(out/depfile(d).relative_to(here)).with_suffix('.olean').stat().st_mtime_ns for d in imports]
    if force or not dest.exists() or dest.stat().st_mtime_ns<max(times):
        ec=probe(m)
        if ec:raise SystemExit(ec)

if __name__=='__main__':
    args=sys.argv[1:]
    if not args: raise SystemExit("task.py HR.Name or task.py --check file.lean or task.py --build HR.Name")
    if args[0]=='--path': print(env['LEAN_PATH']);sys.exit(0)
    if args[0] in ['--build','--rebuild']:
        done=set()
        for m in args[1:]:build(m,done,args[0]=='--rebuild')
    else:
        emit=args[0]!='--check'
        for f in args if emit else args[1:]:
            ec=probe(f,emit)
            if ec:sys.exit(ec)

