from pathlib import Path
import os, sys
base = Path(__file__).resolve().parent
import numpy as np,struct
os.chdir(base)
Q=1<<80
def pack(a,b):
    assert 0<=a<=b and a<Q and b-a<2**48
    return a+((b-a)<<80)
def un(a):
    b=a%(1<<80)
    return b,b+(a>>80)
def pt(v):return (v,v)
def delta(a,b):return (max(0,a[0]-b[1]),a[1]-b[0])
def order(a,b):
    return (pack(*map(min,a,b)),pack(*map(max,a,b)))
def encode(s):return b''.join(int(i).to_bytes(16,'little') for i in s)
def run():
    sz=[]
    with open('pre_grids','rb') as f,open('grids.gen','wb') as out:
        last=None
        while v:=f.read(128):
            r,c,x0,x1,y0,y1,h0,h1=[int.from_bytes(v[16*i:16*i+16],'little') for i in range(8)]
            n=r*c
            X=(x0,x1);H=(h0,h1);Y=(y0,y1)
            if last:assert last==(pack(*X),pack(*Y))
            last=order(X,delta(Y,H))
            a=list(struct.unpack('<%dQ'%n,f.read(n*8)))
            w=[Q//k for k in a]
            h=[Q//(k+1) for k in a]
            assert w[0]<2**70 and a[-1]<2**23
            x=[X]*(n+r)
            for i in reversed(range(n)):
                x[i]=x[i+r][0]-w[i]-1,x[i+r][1]-w[i]
                assert x[i][0]>=0
            y=[(0,0)]*n
            t=[]
            for i in range(n):
                start=pt(0) if not i%r else y[i-1]
                y[i]=(start[0]+h[i],start[1]+h[i]+1)
                assert y[i][1]<=h1
                if i<r:
                    t.append(order(x[i],delta(H,start) if i+1==r else (h[i],h[i]+1)))
                elif i%r:
                    t.append(order(delta(x[i],x[i-1]),delta(y[i-r-1],y[i-1])))
                else:
                    t.append(order((w[i-1],w[i-1]+1),delta(H,y[i-1])))
            t.append(order((w[-1],w[-1]+1),delta(H,y[-1])))
            sh,sw=zip(*t)
            assert len(t)==n+1
            out.write(encode([r,c,pack(*X),pack(*Y),pack(*H),*last]))
            for col in [a,w,h,(pack(*k) for k in x[:n]),(pack(*k) for k in y),sh,sw]:
                out.write(encode(col))
            sz.append(n)
    print(len(sz),sum(sz),max(sz),last)
    with open('pre_boxes','rb') as g:
        start=int.from_bytes(g.read(8),'little')
        pair=lambda:pack(int.from_bytes(g.read(16),'little'),int.from_bytes(g.read(16),'little'))
        assert (pair(),pair())==last
def groups():
    with open('grids.gen','rb') as f:
        while h:=f.read(112):
            r,c,x,y,height,z,w=[int.from_bytes(h[16*i:16*i+16],'little') for i in range(7)]
            n=r*c
            yield r,c,x,y,height,z,w,[f.read(16*(n+int(i>4))) for i in range(7)]
if __name__=='__main__':run()

