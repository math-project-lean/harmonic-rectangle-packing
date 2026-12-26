from pathlib import Path
import os, sys
base = Path(__file__).resolve().parent
import numpy as np
os.chdir(base)
J=45000
N=360448
Q=1<<80
T=1<<47
P=T*J**3
unit=1<<36
def jet(j,x):
    u,k,c=map(int,x)
    assert 0<=j<2**19 and 0<=u<2**28 and 0<=k<2**41 and 0<=c<2**39
    return j+(u<<19)+(k<<47)+(c<<88)+(1<<127)
def write(fname,x):
    if isinstance(x,(bytes,bytearray)):
        Path(fname).write_bytes(x)
    else:
        Path(fname).write_bytes(b''.join(int(i).to_bytes(16,'little') for i in x))
def roll():
    a,b=[np.fromfile('agg'+str(i),dtype='u8').reshape(-1,4) for i in range(2)]
    f,g=[t[J:J+N,1:] for t in (a,b)]
    assert f.sum()+g.sum()==a[:,1:].sum()+b[:,1:].sum()
    d=(f.astype('i8')-g.astype('i8')).cumsum(axis=0)
    c=np.vstack((np.zeros(3,dtype='i8'),d,np.tile(d[-1],(15,1))))
    assert c.min()==0 and c[-1,0]==c[-1,2]==0
    def carry(u,k,t):
        u,k,t=map(int,(u,k,t))
        assert 0<=u<2**34 and 0<=k<2**49 and 0<=t<2**45
        return u+(k<<34)+(t<<83)
    plus=[jet(J+i,x) for i,x in enumerate(f)]
    minus=[jet(J+i,x) for i,x in enumerate(g)]
    state=[carry(*x) for x in c]
    lev=[P//((J+i)**3) for i in range(N+16)]
    cost=[(int(c[i,0]+c[i+16,1]-c[i,1])*unit+int(c[i,2])*(lev[i]+1)-int(c[i+16,2])*lev[i+16])*(J+i+15) for i in range(N)]
    print('peak',max(cost),max(cost)/(48*Q),cost.index(max(cost))+J,'end',state[-1],flush=True)
    assert min(cost)>=0 and max(cost)*100<=4176*Q
    return plus,minus,state,[a+(b<<48) for a,b in zip(lev,lev[16:])]
