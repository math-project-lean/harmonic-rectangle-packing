"""Generate the finite seed, an exact trace and deterministic heuristic constants.
Use in an empty run directory. The geometric checks do not use floating point.
"""
if not __debug__:
    raise RuntimeError("Assertions must be enabled")
from fractions import Fraction as F
from heapq import heappop,heappush
def make(m):
    # Guillotine first part
    Q=1<<112; rest=[]; boxes={0:(F(1),F(1))}; c=1; st=[]
    for i in range(1,m):
        a,b=F(1,i),F(1,i+1)
        while rest and -rest[0][0]>=b:
            _,idx,xy=heappop(rest);boxes[idx]=xy
        best=None
        for idx,(x,y) in list(boxes.items()):
            if min(x,y)<b:
                del boxes[idx]; heappush(rest,(-min(x,y),idx,(x,y)));continue
            for rot,w,h in [(0,a,b),(1,b,a)]:
                if w>x or h>y:continue
                l=x-w;r=y-h
                cost=(min(l,r),max(l,r),x*y,idx,rot)
                if best is None or cost<best[0]:best=(cost,idx,w,h,rot)
        assert best,i
        cost,idx,w,h,rot=best
        x,y=boxes.pop(idx);l=x-w;r=y-h
        cut=int(l*y>r*x)
        for xx,yy in ([(l,h),(x,r)] if cut==0 else [(l,y),(w,r)]):
            if min(xx,yy)<=0:continue
            boxes[c]=(xx,yy); c+=1
        st.append((idx,rot,cut))
    boxes.update({i:b for _,i,b in rest})
    assert sum(x*y for x,y in boxes.values())==F(1,m)
    p=sorted((x*y,min(x,y),max(x,y),i) for i,(x,y) in boxes.items())[::-1]
    with open('seed.txt','w',newline='\n') as f:
        print(m,len(p),file=f)
        for a,x,y,i in p:print(int(x*Q),int(y*Q),file=f)
    with open('cuts.txt','w',newline='\n') as f:
        for s in st:print(*s,file=f)
    print("Seed",m-1,"rectangles and",len(p),"empty boxes")
    # Linear interpolation in each of 64 subintervals per power of 2.
    # v <= (111/50000)*2^36*n^(-1/50) < v+1.
    rhs=(111*(1<<36))**50
    with open("coeff.txt","w",newline="\n") as fp:
        for j in range(10,35):
            for i in range(64):
                u=(64+i)<<(j-6)
                a=50000**50*u
                l,r=0,1<<32
                while r-l>1:
                    mid=(l+r)//2
                    if a*mid**50<=rhs:l=mid
                    else:r=mid
                assert a*l**50<=rhs<a*(l+1)**50
                print(l,file=fp)

if __name__=='__main__':
    make(2000)
