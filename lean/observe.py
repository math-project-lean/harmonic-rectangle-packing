"""Compile the actual Lean computation modules and run the observing driver.

No generated C source is patched. This is a performance and conformance
test, and is not a substitute for a kernel proof of the closed Boolean.
"""
from task import here, out, tmp, env, depfile
import os, subprocess, sys, time, hashlib, json
folder=tmp/'runner80'
folder.mkdir(parents=True,exist_ok=True)
mods=['HR.CoreRect','HR.Tally','HR.Store','HR.Scan','HR.CoreGrid','HR.Execute',
      'HR.Input','HR.Witness','Runner']
def rel(f):return os.path.relpath(f,here)
def digest(f):return hashlib.sha256(f.read_bytes()).hexdigest()
def execargs(argv):
    return subprocess.run(argv,env=ex,cwd=here,check=True)
ex=dict(env,TMP=str(folder),TEMP=str(folder),TMPDIR=str(folder))
exe=folder/'Runner.exe'
def build():
    files=[]
    pinned={}
    for mod in mods:
        src=depfile(mod)
        c=folder/(mod.replace('.','_')+'.c')
        ole=(out/src.relative_to(here)).with_suffix('.olean')
        cmd=['lean','-j2','-s65536','-c',rel(c)]
        if not ole.exists() or ole.stat().st_mtime_ns<src.stat().st_mtime_ns:
            cmd+=['-o',rel(ole)]
        cmd+=[rel(src)]
        print('Building',mod,flush=True)
        execargs(cmd)
        files.append(rel(c))
        pinned[mod]={'source':digest(src),'C':digest(c),'olean':digest(ole)}
    execargs(['leanc','-O3','-flto',*files,'-o',rel(exe)])
    pinned['executable']=digest(exe)
    (folder/'inputs.json').write_text(json.dumps(pinned,indent=2),encoding='ascii')
def run(limit=None):
    name='full' if limit is None else 'cap'+str(limit)
    log=folder/(name+'.log')
    with log.open('wb') as f:
        t0=time.monotonic()
        proc=subprocess.Popen([rel(exe)]+([] if limit is None else [str(limit)]),
            cwd=here,env=ex,stdout=f,stderr=subprocess.STDOUT)
        print('PID',proc.pid,rel(log),flush=True)
        (folder/(name+'.pid')).write_text(str(proc.pid),encoding='ascii')
        rc=proc.wait()
        dt=time.monotonic()-t0
    print(log.read_text(encoding='utf-8',errors='replace')[-1200:])
    print('Elapsed seconds',round(dt,1),'exit',rc)
    return rc
if __name__=='__main__':
    if '--build' in sys.argv:build()
    if '--run' in sys.argv:sys.exit(run())
    for a in sys.argv[1:]:
        if a.isdigit():
            rc=run(a)
            if rc:sys.exit(rc)
