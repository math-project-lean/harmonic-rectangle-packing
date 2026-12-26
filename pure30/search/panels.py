from pathlib import Path
import os, sys
base = Path(__file__).resolve().parent
import numpy as np,struct,itertools
from collections import defaultdict
Q=1<<80
UNIT=1<<36
os.chdir(base)
def read(data,n):return np.memmap('m_'+data,dtype='V16',mode='r').reshape(-1,n)
def get(x):return int.from_bytes(x,'little')
def take(x,a,b):return (x>>a)&((1<<b)-1)
mx=defaultdict(int)
def rec(v,b,s):
    assert 0<=v<(1<<b),(v,b,s)
    mx[s]=max(mx[s],v.bit_length())
    return v
def pack(*l):
    f=0;u=0
    for x,b,s in l:
        u|=rec(x,b,s)<<f
        f+=b
    assert f<=128
    return u
def ceil(a,b):return (a+b-1)//b
def items():
    p=read('panel',7)
    g=read('left',9)
    s=read('top',9)
    t=read('bulk',8)
    left=top=bulk=0
    for i,(a,r,c,x,y,v,h) in enumerate(map(lambda row:map(get,row),p)):
        u=Q//a+1
        b=a+r*c
        floor=Q//b
        assert r*u<=y and u-floor<=(1<<47)
        rec(u,59,'u')
        rec(floor,59,'v')
        def assign(F,w,lo,hi,m,addr=0):
            t,z,e=map(get,F[-3:])
            assert w<=take(t,19,28)*UNIT
            assert m*w*60<=e*take(t,0,19) and hi<=floor
            return [pack((w,59,'width'),(e,67,'extra')),pack((lo,48,'lo'),(hi,48,'hi'),(addr,27,'adr')),t,z,m*hi+e,m*hi]
        z=[]
        for j in range(r):
            D=g[left+j]
            assert get(D[0])==a and get(D[5])==j
            f=a+j;end=f+(c-1)*r
            A=2*Q*c//(f+end)
            L=A*r*r*(c*c-1)//(3*(f+end)**2)
            H=ceil((A+1)*r*r*(c*c-1),12*f*end)
            lo=x-A-1-H;hi=x-A-L
            width=y-(r-1)*floor
            z.append(assign(D,width,lo,hi,1)+[pack((A,63,'A'),(L,46,'L')),rec(H,46,'D')])
        left+=r
        cap=[]
        if c<520:
            for j in range(c):
                D=s[top+j]
                assert get(D[0])==a and get(D[5])==j
                f=a+j*r+1;end=f+r-1
                width=Q//(end-1)+1
                lo=y-ceil(r*(Q//f+1+Q//end+1),2)
                hi=y-r*(2*Q//(f+end))
                assert y*(f+end)<=hi*(f+end)+2*Q*r
                assert Q*r*(f+end)+lo*(2*f*end)<=y*(2*f*end)
                cap.append(assign(D,width,lo,hi,1,f))
            top+=c
        else:
            D=t[bulk]
            assert get(D[0])==a
            bulk+=1
            cap.append(assign(D,u,y-r*u,y-r*floor,c))
        core=((c+r*r)*(u-floor),r*r*(u-floor))
        yield (r,c if c<520 else 0),(a,c,x,y,u,floor,z,cap,core)
    assert (left,top,bulk)==(len(g),len(s),len(t))
def write_groups(N=8192):
    batches=defaultdict(list)
    for key,row in items():batches[key].append(row)
    print(len(batches),mx,flush=True)
    batches=sorted(batches.items())
    with open('panels.gen','wb') as o:
        for (r,k),rows in batches:
            step=min(N//max(k,r),max(1,120000//(k+r+10)),1024)
            for i in range(0,len(rows),step):
                g=rows[i:i+step]
                n=len(g)
                def flatten(idx):return list(itertools.chain.from_iterable(zip(*(t[idx] for t in g))))
                L=flatten(6);S=flatten(7)
                assert len(L)==r*n and len(S)==max(k,1)*n
                R=sum(x[4] for x in L+S)+sum(x[8][0] for x in g)
                H=sum(x[5] for x in L+S)+sum(x[8][1] for x in g)
                o.write(struct.pack('<QQQ',r,k,n)+R.to_bytes(16,'little')+H.to_bytes(16,'little'))
                for col in list(zip(*g))[:6]+[list(zip(*L))[i] for i in [0,1,2,3,6,7]]+list(zip(*S))[:4]:
                    o.write(b''.join(x.to_bytes(16,'little') for x in col))
if __name__=='__main__':write_groups()

