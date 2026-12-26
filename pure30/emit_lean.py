"""Reproduce lean/P30/Evidence from the small table layout in tables/.

This optional, offline generator embeds every natural-number table directly.
The finished proof needs neither this script nor its inputs during compilation.
"""
from pathlib import Path
import argparse
from encoding import Supply
base=Path(__file__).resolve().parent
root=base/'tables'
out=None
supply=None
prefix='@'
def read(name):return (root/(name+'.txt')).read_text().splitlines()
lanes=['src','dst','start','stop','plus','minus']
nets=[0,2,4,5]
# The .lean files are supplied. No Python arithmetic is trusted by Lean.
# A new cell index, bad numeral or missing table will have to pass all tests.
def qualify(m):
    return m if '.' in m else 'P30.Evidence.'+m

class Code:
    def __init__(self, imports=(), ns='P30.Evidence'):
        self.src=''.join(f'import {qualify(v)}\n' for v in imports)+"""
set_option maxHeartbeats 40000000
set_option maxRecDepth 65536
set_option linter.unusedVariables false
noncomputable section
open P30
namespace """+ns+'\n'
        self.ns=ns
        self.write('set_option Elab.async false')
    def write(self,s):self.src+=s+'\n'
    def save(self,name):
        self.write('end '+self.ns+'\nend')
        if name=='Answer':self.write(RESULT)
        supply.write(out/(name+'.lean'),self.src)
        return name
    def decl(self,name,kind,expr):self.write(f'noncomputable def {name} : {kind} := {expr}')
    def th(self,name,kind,expr):self.write(f'theorem {name} : {kind} := {expr}')
    def ck(self,name,e):self.th(name,e+' = true','by decide +kernel')
def contents(n):return [s.split() for s in read('net'+str(n))]
def dimensions(n):return tuple(map(int,contents(n)[0][1:]))
def bank(v,i0=0):
    if len(v)==1:return '(.leaf '+v[0]+')'
    m=len(v)//2
    return f'(.fork {i0+m} {bank(v[:m],i0)} {bank(v[m:],i0+m)})'
def network(k):
    h,w=dimensions(k)
    modules=[]
    j=0
    while j<h:
        start=j
        size=0
        src=Code(['P30.Binary'])
        while j<h and size<145000000:
            name=f'B{k}_{j}'
            size+=(supply.directory/name).stat().st_size
            src.decl(f'cell{k}_{j}','Bank Slab',f'parts% "{prefix}{name}" {2 if k==0 else 1}')
            j+=1
        modules.append(src.save(f'Net{k}_{start}'))
    src=Code(modules)
    src.decl(f'map{k}','Network',f'⟨{h},{w},{bank([f"cell{k}_{i}" for i in range(h)])}⟩')
    return src.save(f'Net{k}')
class Plans:
    def __init__(self):
        self.routes=[{} for _ in range(6)]
        self.extra={}
        for net in nets:
            h,w=dimensions(net)
            for idx,(name,n,k) in enumerate(contents(net)[1:]):
                v,id=name.split('_')
                r=(idx if idx<h else idx-h,int(n),int(k))
                if v.startswith('G'):
                    self.extra[v[1:],int(id)]=r
                else:self.routes[int(v)][int(id)]=r
        self.blocks=[list(map(int,s.split())) for s in read('blocks')]
        self.jobs=[[]for _ in self.blocks]
        for line in read('jobs'):
            a,b,i,t,r,s,*args=line.split()
            self.jobs[int(a)].append((int(b),int(i),t,int(r),int(s),list(map(int,args))))
        self.decks=[list(map(int,l.split())) for l in read('roll')]
D=Plans()
def codeFor(src,v,name,n,k):
    if not k:return '0'
    mask='mask'+name.replace('-','x')
    src.decl(mask,'Nat',f'unstripe {n} (literal% "{prefix}C{name}")')
    return mask
def closeGroup(src,v,j):
    i,n,k=D.extra[str(v),j]
    name=f'G{v}_{j}'
    code=codeFor(src,v,name,n,k)
    src.decl(name,'Nat',f'literal% "{prefix}{name}"')
    src.ck('zero'+name,f'Grouped.test {n} {name}')
    src.ck('ok'+name,f'Slab.compare {k} {code} (map{v}.col {i}) (.one {n} {name})')
    src.th('v'+name,f'Aligned signFee map{v}.col {i} 1 0',f'Aligned.closed (k:={k}) (code:={code}) (n:={n}) (d:={name}) ok{name} zero{name}')
def leaf(src,I,row):
    j,ix,t,r,s,args=row
    id=f'{I}_{j}'
    f='f'+id
    load=lambda i:f'(a{I}.atKey {i+ix})'
    cols=lambda a,b:','.join(load(i) for i in range(a,b))
    flags=lambda a:'true' if a else 'false'
    w='w'+id
    ok='ok'+id
    res=f'{r} {s}' if t in ['Waste','Line','Panels'] else ''
    if t in ['Double','Turn','Split']:
        k={'Double':'double','Turn':'turn','Split':'pieces'}[t]
        xs=' '.join(map(str,args))
        src.decl(w,'Sheet',f'{k}Table {xs}')
        src.th('v'+id,f'{w}.Valid',f'{k}Valid (by decide +kernel)')
        return w,'v'+id
    if t=='Panels':
        n,row_cnt,k=args
        fields=f'{n},{row_cnt},{k},'+cols(0,6)+',⟨'+cols(6,10)+'⟩,'+cols(10,12)+',⟨'+cols(12,16)+'⟩'
    elif t=='Mosaic':
        fields=','.join(map(str,args))+','+cols(0,7)
    else:
        fields=str(args[0])+','+cols(0,{'Line':10,'Waste':3,'Cut':9,'Slice':8}[t])
    src.decl(f,t,'⟨'+fields+'⟩')
    src.decl(w,'Sheet',f'{f}.table {res}'.rstrip())
    if t=='Mosaic':
        src.ck(ok,f'{f}.basic');src.ck('edge'+id,f'{f}.edge')
        src.th('v'+id,f'{w}.Valid',f'{f}.valid {ok} edge{id}')
    else:
        argsTest=' '.join(map(flags,args[1:])) if t in ['Line','Cut'] else ''
        src.ck(ok,f'{f}.test {argsTest} {res}'.rstrip())
        src.th('v'+id,f'{w}.Valid',f'{f}.valid {ok}')
    return w,'v'+id
def bundle(src,I):
    src.decl(f'a{I}','Bank Nat',f'arrays% "{prefix}L{I}"')
    B=[leaf(src,I,row) for row in D.jobs[I]]
    def make(lo,hi):
        root=f'p{I}' if hi-lo==len(B) else f'p{I}_{lo}_{hi}'
        if hi==lo+1:
            w,v=B[lo]
            if len(B)>1:return w,v
            src.decl(root,'Sheet',w)
            src.th('v'+root,f'{root}.Valid',v)
        else:
            mid=(lo+hi)//2
            a,h=make(lo,mid)
            b,g=make(mid,hi)
            src.decl(root,'Sheet',f'{a}.join {b}')
            src.th('v'+root,f'{root}.Valid',f'Sheet.Valid.join {h} {g}')
        return root,'v'+root
    return make(0,len(B))
def route(src,I,v):
    r=D.routes[v][I];j,n,k=r
    net=v-v%2 if v<4 else v
    f=f'map{net}.'+('row' if v>=4 or not v%2 else 'col')
    name=f'{v}_{I}'
    code=codeFor(src,v,name,n,k)
    l=lanes[v]
    src.ck('wOk'+name,f'Slab.compare {k} {code} (Lane.{l}.get p{I}) ({f} {j})')
    src.th('r'+name,f'Lane.{l}.Agrees {f} {j} 1 p{I}',f'Lane.route .{l} (k:={k}) (code:={code}) wOk{name}')
def P(a):return '⟨'+','.join(map(str,a))+'⟩'
zero=[0]*6
def plus(a,b):return [u+v for u,v in zip(a,b)]
def delta(i):return [int(v!=0) for v in D.blocks[i][-6:]]
acc=[zero]
for i in range(len(D.blocks)):acc.append(plus(acc[-1],delta(i)))
def mesh():
    s=Code(['P30.Sent','P30.CheckSlice','P30.CheckPanels','P30.CheckLine','P30.CheckWaste']+[f'Net{net}' for net in nets])
    s.decl('mesh','Mesh','⟨map0,map2,map4,map5⟩')
    s.th('shape',f'SameSize mesh {P(acc[-1])} {len(D.decks)-1}','by unfold SameSize; decide +kernel')
    return s.save('Maps')
def certify(src,i):
    w,k=bundle(src,i)
    facts=[]
    for v in range(6):
        if delta(i)[v]:
            assert D.routes[v][i][0]==acc[i][v]
            route(src,i,v)
            facts.append(f'r{v}_{i}')
        else:
            facts.append(f'Lane.skip .{lanes[v]} (by decide +kernel)')
    src.th(f'h{i}',f'Sent mesh {w} {P(acc[i])} {P(delta(i))}',P([k]+facts))
    return w,f'h{i}',i,i+1
def combine(src,parts,fn):
    if len(parts)==1:return parts[0]
    u=len(parts)//2
    a=combine(src,parts[:u],fn);b=combine(src,parts[u:],fn)
    return fn(src,a,b)
def joinSheets(src,a,b):
    x,v,i,m=a
    y,h,j,k=b
    assert j==m
    n=P([a-b for a,b in zip(acc[k],acc[i])])
    name=f'S{i}_{k}';th='v'+name
    src.decl(name,'Sheet',f'{x}.join {y}')
    src.th(th,f'Sent mesh {name} {P(acc[i])} {n}',f'Sent.join {v} {h}')
    return name,th,i,k
def controls(src,v,id,target,fn,ev,tag):
    i,n,k=D.routes[v][id]
    code=codeFor(src,v,f'{v}_{id}',n,k)
    src.ck('ck'+tag,f'Slab.compare {k} {code} {target} ({fn} {i})')
    src.th('ok'+tag,f'Aligned {ev} {fn} {i} 1 (Slab.eval {ev} {target})',f'Aligned.start (k:={k}) (code:={code}) ck{tag}')
    return 'ok'+tag
def anchors(src):
    src.decl('entryNums','Bank Nat',f'arrays% "{prefix}inlet"')
    src.decl('enter','Slab','⟨1888,entryNums.atKey 0,entryNums.atKey 1⟩')
    src.th('entered','inlet enter','by unfold inlet; decide +kernel')
    for i,(target,fn,ev,tag) in enumerate([
        ('outlet','map0.row','signPort','Exit'),('enter','map0.col','signPort','In'),
        ('stopMark','map2.row','signEnd','Finish'),('firstMark','map2.col','signEnd','Begin')]):
        controls(src,i,-1,target,fn,ev,tag)
def deckLeaf(src,x):
    j,a,n=x
    key=f'dataD{j}';d=f'd{j}'
    src.decl(key,'Bank Nat',f'arrays% "{prefix}W{j}"')
    src.decl(d,'Deck','⟨'+f'{n},{a},'+','.join(f'{key}.atKey {k}' for k in range(3))+'⟩')
    src.ck(f'wd{j}',f'{d}.test ({key}.atKey 3)')
    a1,a2=acc[-1][4:]
    x=controls(src,4,-1-j,d+'.start','map4.row','signFee',f'Da{j}')
    y=controls(src,5,-1-j,d+'.stop','map5.row','signFee',f'Db{j}')
    src.th('v'+d,f'Priced mesh {d} {a1+j} {a2+j} 1',P([f'{d}.valid_of_test wd{j}',x,y]))
    return d,'v'+d,j,j+1
def deckJoin(src,a,b):
    x,v,i,m=a;y,h,j,k=b
    assert j==m
    name=f'd{i}_{k}'
    a1,a2=acc[-1][4:]
    src.decl(name,'Deck',f'{x}.join {y}')
    src.ck('e'+name,f'{x}.chain {y}')
    src.th('v'+name,f'Priced mesh {name} {a1+i} {a2+i} {k-i}',f'Priced.join {v} {h} e{name}')
    return name,'v'+name,i,k
def windows():
    s=Code(['Maps','P30.Anchors'])
    anchors(s)
    d,h,i,j=combine(s,[deckLeaf(s,l) for l in D.decks[1:]],deckJoin)
    s.ck('ending',f'{d}.closed {D.decks[0][1]}')
    return s.save('Ends')


def balances(s,v,L,R):
    for j in range(L,R):
        closeGroup(s,v,j)
    return combine(s,[(f'vG{v}_{j}',j,j+1) for j in range(L,R)],lambda src,a,b:joinBalance(src,v,a,b))
def joinBalance(s,v,a,b):
    h,i,m=a;g,j,k=b
    assert m==j
    name=f'z{v}_{i}_{k}'
    s.th(name,f'Aligned signFee map{v}.col {i} {k-i} 0',f'Aligned.zeros {h} {g}')
    return name,i,k
def packet(s,i,k):
    return combine(s,[certify(s,j) for j in range(i,k)],joinSheets)
def ranges(first,end,step):return [(i,min(end,i+step)) for i in range(first,end,step)]
def generate():
    out.mkdir(parents=True, exist_ok=True)
    for v in nets:
        network(v)
    mesh()
    names=[windows()]
    segments=[]
    for i,k,h in [(0,132,12),(132,243,37),(243,324,41),(324,378,9),(378,410,16),(410,412,2)]:
        for u,v in ranges(i,k,h):
            src=Code(['Maps'])
            segments.append(packet(src,u,v))
            names.append(src.save(f'Packs{u}'))
    pieces={}
    for v in (4,5):
        arr=[]
        for i,j in ranges(0,dimensions(v)[1],63):
            src=Code([f'Net{v}'])
            arr.append(balances(src,v,i,j))
            names.append(src.save(f'Credit{v}_{i}'))
        pieces[v]=arr
    s=Code(['P30.Assembly','HR.Geometry']+names)
    w,vw,_,_=combine(s,segments,joinSheets)
    h,l=[combine(s,pieces[k],lambda src,a,b:joinBalance(src,k,a,b))[0] for k in (4,5)]
    valR,valS=map(sum,zip(*(row[2:4] for row in D.blocks)))
    s.th('exactTotals',f'{w}.costR = {valR} ∧ {w}.costS = {valS}', 'by decide +kernel')
    s.th('paidAll',f'100*{w}.costR ≤ HR.Fixed.Q ∧ 1000*{w}.costS ≤ 6*HR.Fixed.Q','by rw [exactTotals.1,exactTotals.2]; decide +kernel')
    s.th('answer','HarmonicPacking.UnitSquareQuestion',f'P30.assembled {vw} vd0_44 entered okExit okIn okFinish okBegin {h} {l} shape ending paidAll')
    s.save('Answer')
    return names



RESULT = """
namespace HarmonicPacking

theorem unit_square_packing : UnitSquareQuestion :=
  P30.Evidence.answer

theorem one_based_packing : GeometricConclusion :=
  geometric_of_packing unit_square_packing

#check unit_square_packing
#print axioms unit_square_packing
#check one_based_packing
#print axioms one_based_packing

end HarmonicPacking
"""

if __name__ == "__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('raw',type=Path)
    parser.add_argument('destination',type=Path)
    args=parser.parse_args()
    supply=Supply(args.raw,base/'raw.sha256')
    out=args.destination.resolve()
    if not out.is_relative_to(base.parent) or out.exists():
        raise ValueError('use a fresh directory within this problem')
    generate()
    supply.verify()
