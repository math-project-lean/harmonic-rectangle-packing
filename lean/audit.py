"""Check all declarations in the dependency closure, and replay them in the kernel."""
from task import here, tmp, out, env, depfile
import subprocess,hashlib,re,sys,os,json,time
from pathlib import Path
home=tmp/'audit'
home.mkdir(exist_ok=True)
ex=dict(env,TMP=str(home),TEMP=str(home),TMPDIR=str(home))
def oid(m):return (out/depfile(m).relative_to(here)).with_suffix('.olean')
def digest(f):return hashlib.sha256(f.read_bytes()).hexdigest()
def deps(m):
    names=re.findall(r'^\s*(?:(?:public|meta)\s+)*import\s+([A-Za-z0-9_.]+)',depfile(m).read_text(encoding='utf-8'),re.M)
    return [name for name in names if depfile(name).is_file()]
def order(target):
    found={}
    def visit(m):
        if m in found:return
        for p in deps(m):visit(p)
        found[m]=None
    visit(target)
    return list(found)
def snapshot(modules):
    return {m:dict(source=digest(depfile(m)),object=digest(oid(m))) for m in modules}
def run(name,argv,mark):
    log=home/(name+'.txt')
    t0=time.monotonic()
    print('Checking',name,flush=True)
    with log.open('wb') as f:
        code=subprocess.run(['lean','-j2','-s65536','-T0',*argv],env=ex,cwd=here,stdout=f,stderr=subprocess.STDOUT).returncode
    body=log.read_text(encoding='utf-8',errors='replace')
    elapsed=round(time.monotonic()-t0,2)
    print(body[-1100:],'exit',code,'seconds',elapsed,flush=True)
    if code or mark not in body or 'PANIC' in body or 'uses sorry' in body:
        raise SystemExit(1)
    return dict(exit=code,hash=digest(log),seconds=elapsed)
def main(args):
    target=next((x for x in args if x.startswith('HR.')),'HR.Conclusion')
    tag=target.split('.')[-1]
    mods=order(target)
    snap=snapshot(mods)
    native='HR.Evaluated' in mods
    print('Modules',len(mods),'target',target,'native evaluation',native,flush=True)
    res={}
    if '--kernel-only' not in args:
        src=(here/'Review.lean.in').read_text(encoding='utf-8')
        src=src.replace('IMPORT_LINE','import '+target).replace('NATIVE_ENABLED','true' if native else 'false').replace('MODULE_NUMBER',str(len(mods)))
        file=home/(tag+'Review.lean')
        file.write_text(src,encoding='utf-8',newline='\n')
        res['axioms']=run(tag+'-axioms',[os.path.relpath(file,here)],'AXIOMS PASS')
    if '--axioms-only' not in args:
        res['kernel']=run(tag+'-kernel',['--run','CheckKernel.lean',*mods],'KERNEL PASS')
    if snap != snapshot(mods):raise RuntimeError('Proof input changed during review')
    if 'kernel' in res and 'axioms' in res:
        res.update(dict(target=target,modules=snap,native=native,tools={x:digest(here/x) for x in ['audit.py','Review.lean.in','CheckKernel.lean']},
            version=subprocess.check_output(['lean','--version'],env=ex,cwd=here).decode().strip()))
        (home/(tag+'.json')).write_text(json.dumps(res,indent=2),encoding='utf-8')
if __name__=='__main__':main(sys.argv[1:])
