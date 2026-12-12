"""Produce untrusted grid hints for the Lean replay, in this problem only.

The hints name a partition schedule. No C++ output is imported as an axiom.
The Lean program checks every cut and computes the terminal table itself.
"""
from pathlib import Path
import os, subprocess, shutil, sys, argparse
here=Path(__file__).resolve().parent
root=here.parent
job=root/'temp'/'lean20'/'regenerate80'
job.mkdir(parents=True,exist_ok=True)
env=dict(os.environ,TMP=str(job),TEMP=str(job),TMPDIR=str(job))
def create():
    shutil.copyfile(here/'data'/'grid_hints.cpp',job/'schedule.cpp')
    for f in ['coeff.txt','seed.txt']:
        shutil.copyfile(root/'certificates'/'round20'/f,job/f)
    subprocess.run(['g++','-O3','-Wall','-Wextra','-std=c++20','schedule.cpp','-o','schedule.exe'],check=True,cwd=job,env=env)
    with (job/'run.log').open('w',encoding='utf-8') as log:
        subprocess.run([str(job/'schedule.exe')],check=True,cwd=job,env=env,stdout=log,stderr=subprocess.STDOUT)
def hints(path):
    steps=[list(map(int,row.split())) for row in path.read_text().splitlines()]
    assert all(len(row)==4 and min(row)>0 for row in steps)
    assert steps[-1][0]==2**33
    print('Grid commands',len(steps),'tiles',sum(r*c for _,r,c,_ in steps))
    coeff=[int(a) for a in (root/'certificates'/'round20'/'coeff.txt').read_text().splitlines()]
    assert len(coeff)==1600
    data=['import HR.Scan', '', '/-! Untrusted input data. Every geometric inequality is checked in Lean. -/',
          'namespace HR.Fixed.Witness','']
    def chunks(f,typ,xs):
        names=[]
        for k in range(0,len(xs),32):
            name=f+str(k//32)
            names.append(name)
            data.append('private def '+name+' : List '+typ+' :=\n  ['+',\n   '.join(xs[k:k+32])+']\n')
        data.append('def '+f+' : List '+typ+' :=\n  '+' ++ '.join(names)+'\n')
    chunks('commands','Instruction',['⟨'+', '.join(map(str,row))+'⟩' for row in steps])
    chunks('coeffs','Nat',list(map(str,coeff)))
    data+=['end HR.Fixed.Witness','']
    return '\n'.join(data)

def input_text():
    text=(here/'HR'/'StartTrace.lean').read_text(encoding='utf-8')
    block=text[text.index('def reservoirFloor'):text.index('end HR.Start',text.index('def reservoirFloor'))].strip()+'\n'
    code=(here/'HR'/'StartCore.lean').read_text(encoding='utf-8')
    convert=code[code.index('def ofFloors'):code.index('structure Size')].strip()+'\n'
    return ('import HR.CoreRect\n\n/-! Integer input for the verifier, compared definitionally with the verified seed. -/\nnamespace HR.Fixed.Input\n\n'+block+'\n\n'+convert+'\n\ndef P : Rect := ofFloors reservoirFloor\ndef waiting : List Rect := waitingFloors.map ofFloors\n\nend HR.Fixed.Input\n').replace('ℕ','Nat')

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--rerun-search',action='store_true',help='Spend time on the optional C++ hint search')
    p.add_argument('--write',action='store_true',help='Regenerate the two data modules')
    args=p.parse_args()
    subprocess.run([sys.executable,'-B','HR/StartGenerate.py','--check'],cwd=here,env=env,check=True)
    path=here/'data'/'grid.txt'
    if args.rerun_search:
        create()
        if path.read_text(encoding='ascii')!=(job/'grid.txt').read_text(encoding='ascii'):
            raise SystemExit('The new search produced different hints. Proof inputs were left unmodified.')
    for name,text in [('Input',input_text()),('Witness',hints(path))]:
        target=here/'HR'/(name+'.lean')
        if args.write:target.write_text(text,encoding='utf-8',newline='\n')
        if target.read_text(encoding='utf-8').strip()!=text.strip():raise SystemExit('Data mismatch: '+name)
        print('matched',name)
