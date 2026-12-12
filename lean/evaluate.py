"""Use only Lean's own generated C for the finite native_decide calculation.

All outputs remain under this problem. Running 'prove' is intentionally
separate from the ordinary proof of correctness of the Boolean checker.
"""
from task import here,out,tmp,env,depfile,build
from pathlib import Path
import os, subprocess, sys, time, hashlib, json, platform
d=tmp/'native'
d.mkdir(parents=True,exist_ok=True)
ex=dict(env,TMP=str(d),TEMP=str(d),TMPDIR=str(d))
mods=['HR.CoreRect','HR.Tally','HR.Store','HR.Scan','HR.CoreGrid','HR.Execute',
      'HR.Input','HR.Witness','HR.Runtime']
def rel(path):return os.path.relpath(path,here)
def digest(file):return hashlib.sha256(file.read_bytes()).hexdigest()
def olean(name):return (out/depfile(name).relative_to(here)).with_suffix('.olean')
dll=d/('libHR_Runtime.'+('dll' if os.name=='nt' else 'dylib' if platform.system()=='Darwin' else 'so'))
manifest=d/'compiled.json'
prooffile=depfile('HR.Evaluated')
def pinned():
    return {m:dict(source=digest(depfile(m)),olean=digest(olean(m))) for m in mods}
def compile_lib():
    build('HR.Runtime',set())
    files=[]
    for m in mods:
        src=depfile(m)
        c=d/(m.replace('.','_')+'.c')
        subprocess.run(['lean','-j2','-s65536','-c',rel(c),rel(src)],env=ex,cwd=here,check=True)
        files.append(c)
    opts=['-O3','-DLEAN_EXPORTING','-shared']
    if '--lto' in sys.argv:opts.append('-flto')
    print('leanc',opts,'modules',mods,flush=True)
    subprocess.run(['leanc',*opts,*map(rel,files),'-o',rel(dll)],env=ex,cwd=here,check=True)
    record=dict(modules=pinned(),library=digest(dll),options=opts,
                compiler=subprocess.check_output(['lean','--version'],env=ex,cwd=here).decode().strip(),
                generatedC={m:digest(c) for m,c in zip(mods,files)})
    manifest.write_text(json.dumps(record,indent=2),encoding='ascii')
    print('Runtime library',rel(dll),record['library'],flush=True)

def invoke(name,path,emit=None):
    original=json.loads(manifest.read_text(encoding='ascii'))
    if original['modules'] != pinned() or original['library'] != digest(dll):
        raise RuntimeError('Rebuild after any change to the runtime')
    cmd=['lean','-j2','-s65536','-T0','--plugin='+rel(dll)]
    if emit:cmd+=['-o',rel(emit)]
    cmd+=[rel(path)]
    srcHash=digest(path)
    before=dict(command=cmd,inputs=original,source=srcHash)
    (d/(name+'-input.json')).write_text(json.dumps(before,indent=2),encoding='ascii')
    print(cmd,flush=True)
    log=d/(name+'.log')
    t0=time.monotonic()
    utc=time.strftime("%Y-%m-%dT%H:%M:%SZ",time.gmtime())
    with log.open('wb') as output:
        p=subprocess.Popen(cmd,cwd=here,env=ex,stdout=output,stderr=subprocess.STDOUT)
        (d/(name+'.pid')).write_text(str(p.pid))
        print('PID',p.pid,flush=True)
        rc=p.wait()
    elapsed=time.monotonic()-t0
    print(log.read_text(encoding='utf-8',errors='replace')[-2000:])
    print('Exit',rc,'elapsed',elapsed,flush=True)
    if rc:sys.exit(rc)
    if srcHash!=digest(path) or original['modules']!=pinned() or original['library']!=digest(dll):
        raise RuntimeError('inputs changed during evaluation')
    if emit:
        record=dict(command=cmd,inputs=original,source=srcHash,output=digest(emit),
                    log=digest(log),exit=rc,seconds=elapsed,start_utc=utc,
                    end_utc=time.strftime("%Y-%m-%dT%H:%M:%SZ",time.gmtime()))
        (d/'evaluation.json').write_text(json.dumps(record,indent=2),encoding='ascii')
if __name__=='__main__':
    if 'build' in sys.argv:compile_lib()
    if 'test' in sys.argv:invoke('test',here/'VerifySpeed.lean')
    if 'prove' in sys.argv:
        if olean('HR.Evaluated').is_file():
            raise SystemExit('The evaluation object already exists. Use the recorded result or a separate clean build.')
        invoke('proof',prooffile,olean('HR.Evaluated'))

