"""Compare the optional C++ measurements with the compiled Lean driver.
The proof never uses these measurements. No inference about the progress
of native_decide follows from an independent observing run.
"""
import argparse,re
from pathlib import Path
from fractions import Fraction
here=Path(__file__).resolve().parent
scratch=here.parent/'temp'/'lean20'
def required(test,msg):
    if not test:raise SystemExit(msg)
def parse(path):
    body=path.read_text(encoding='utf-8')
    rows=[[int(v) for v in x] for x in re.findall(r'^grid (\d+) index (\d+) held (\d+) R (\d+) elapsed_ms (\d+)\r?$',body,re.M)]
    return body,rows
def table(path):
    return [list(map(int,x.split())) for x in path.read_text(encoding='ascii').splitlines() if x.strip()]
def compare(recorded,partial):
    ref=here/'receipts' if recorded else scratch/'regenerate80'
    out=here/'receipts' if recorded else scratch/'runner80'
    data=table(here/'data'/'grid.txt')
    r=table(ref/'stages.tsv')
    body,l=parse(out/'full.log')
    for k,(a,b) in enumerate(zip(r,l),1):
        required(a==b[:4] and a[0]==k and a[1]==data[k-1][0],f'Grid {k} mismatch C++ {a} Lean {b}')
    print('matching grid records',min(len(l),len(r)),'of',len(data))
    if l:
        j,n,p,running,elapsed=l[-1]
        print('observed grid',j,'next index',n,'held',p,'elapsed seconds',elapsed/1000)
        if len(l)>10:
            a=l[-11]
            print('recent labels / second', round(1000*(n-a[1])/max(1,elapsed-a[4])))
    if partial:return
    required(len(l)==len(r)==len(data),'incomplete measurement')
    vals=dict((k,int(v)) for k,v in (x.split() for x in (ref/'totals.txt').read_text(encoding='ascii').splitlines()))
    required('indices true reservoir true tally true' in body,'negative or incomplete Lean evaluation')
    required('index 8589934592 held 0' in body,'incomplete label range')
    tail=body[body.rfind('index 8589934592 held 0'):]
    dimensions=list(map(int,re.findall(r'(?:lo|hi)\s*:=\s*(\d+)',tail)))
    expected=[vals[k] for k in ['short_lo','short_hi','long_lo','long_hi']]
    required(dimensions==expected,f'Reservoir mismatch {dimensions}, {expected}')
    summary=re.fullmatch(r'width score (\d+)\nlong (\d+) short (\d+)\n'
                         r'indices true reservoir true tally true elapsed_ms (\d+)\n?',
                         tail[tail.index('width score '):])
    required(summary, 'missing or malformed terminal summary')
    for key,value in zip(('peak','long','short'),summary.groups()[:3]):
        required(int(value)==vals[key],f'{key} mismatch: {value} versus {vals[key]}')
    required(int(summary[4])>=l[-1][4],'inconsistent elapsed time')
    sc=1<<64
    Q=1<<80
    M=1<<33
    R=Fraction(vals['long'],sc)
    S=Fraction(vals['short'],sc)
    L=Fraction(vals['peak'],48*sc)
    required(L<=Fraction(87,100) and R<=Fraction(1,100) and S<=Fraction(6,1000),'budget mismatch')
    a,b,c,d=expected
    required(b<=c and 4*Q*Q<=25*a*a*M and d*d*M<=4*Q*Q and 20*b*d*M<=11*Q*Q,'reserve test failed')
    print('all summaries match, maximum starts at',vals['left'])
    print('display decimals',float(L),float(R),float(S))
    print('exact grid labels',sum(r*c for _,r,c,_ in data))
    print('COMPARISON PASS')
if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--progress',action='store_true')
    p.add_argument('--recorded',action='store_true')
    a=p.parse_args()
    compare(a.recorded,a.progress)
