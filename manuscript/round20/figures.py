"""Draw two scale-accurate examples for the paper. No proof uses the figures."""
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor
from fractions import Fraction as F
from itertools import combinations

navy = '#17344C'
deep = '#116861'
teal = '#AEDAD1'
light = '#E3EFF3'
gold = '#F5CD85'
rust = '#CE551B'

def rect(c, x, y, w, h, fill, stroke=navy, lw=.55):
    c.setLineWidth(lw)
    c.setStrokeColor(HexColor(stroke))
    c.setFillColor(HexColor(fill))
    c.rect(float(x),float(y),float(w),float(h),fill=1,stroke=1)


def label(c,x,y,txt,col=navy,size=10,font='Helvetica-Bold'):
    c.setFillColor(HexColor(col))
    c.setFont(font,size)
    c.drawCentredString(float(x),float(y),txt)


def line(c, x, y, endx, endy, col=navy, lw=.45):
    c.setStrokeColor(HexColor(col))
    c.setLineWidth(lw)
    c.line(float(x),float(y),float(endx),float(endy))


def row():
    c=Canvas('row.pdf',pagesize=(452,129),invariant=1)
    c.setTitle('An exact row with numbered rectangles')
    n0,n1=12,17
    e,H=F(9,200),F(19,200)
    W=sum(F(1,n) for n in range(n0,n1))+e
    unit=F(419)/W
    x,y=26,19
    for i in range(n0,n1):
        w=unit/i
        h=unit/(i+1)
        g=unit*H-h
        rect(c,x,y,w,h,light)
        rect(c,x,y+h,w,g,teal)
        label(c,x+w/2,y+h/2-3,str(i))
        label(c,x+w/2,y+h+g/2-2.8,'G',deep,9)
        x+=w
    rect(c,x,y,e*unit,H*unit,gold)
    label(c,x+e*unit/2,y+H*unit/2-3,'E',navy,11)
    label(c,x+e*unit/2,3,'e',navy,11,'Times-Italic')
    line(c,x,16,x+e*unit,16)
    for pos in (x,x+e*unit):line(c,pos,14,pos,18)
    line(c,18,y,18,y+H*unit)
    for pos in (y,y+H*unit):line(c,15,pos,21,pos)
    label(c,8,y+H*unit/2-3,'H',navy,11,'Times-Italic')
    label(c,(x+26)/2,3,'W - e',navy,11,'Times-Italic')
    line(c,26,16,x,16)
    line(c,26,14,26,18)
    c.showPage();c.save()


def grid():
    c=Canvas('grid.pdf',pagesize=(452,195),invariant=1)
    c.setTitle('A staggered grid and an enlarged internal opening')
    r,k=3,4
    n=lambda i,j: 10+i+r*j
    X=sum(F(1,n(0,j)) for j in range(k))+F(1,60)
    Y=sum(F(1,n(i,0)+1) for i in range(r))+F(1,75)
    x=lambda i,j: X-sum(F(1,n(i,v)) for v in range(j,k))
    y=lambda i,j: sum(F(1,n(v,j)+1) for v in range(i))
    cells=[]
    for i in range(r):
        cells.append((0,y(i,0),x(i,0),y(i+1,0) if i<r-1 else Y,gold,''))
        for j in range(k):
            cells.append((x(i,j),y(i,j),x(i,j+1),y(i+1,j),light,str(n(i,j))))
            if i and j:cells.append((x(i-1,j),y(i,j),x(i,j),y(i,j-1),rust,''))
    for j in range(k):
        cells.append((x(r-1,j),y(r,j),x(r-1,j+1),Y,teal,''))
    assert all(0<=a<b<=X and 0<=d<e<=Y for a,d,b,e,*_ in cells)
    assert sum((b-a)*(e-d) for a,d,b,e,*_ in cells)==X*Y
    for (a,d,b,e,*_), (f,g,h,l,*_) in combinations(cells,2):
        assert b<=f or h<=a or e<=g or l<=d

    s=F(181)/Y
    def picture(xoff,yoff,scale,nums):
        for a,d,b,e,fill,txt in cells:
            rect(c,xoff+a*scale,yoff+d*scale,(b-a)*scale,(e-d)*scale,fill,lw=.47)
            if txt and nums:label(c,xoff+(a+b)*scale/2,yoff+(d+e)*scale/2-3,txt,navy,9.8)
    picture(4,7,s,True)
    i,j=2,2
    mid=(x(i-1,j)+x(i,j))/2
    midy=(y(i,j)+y(i,j-1))/2
    p,q=4+mid*s,7+midy*s
    c.setStrokeColor(HexColor(deep));c.setLineWidth(1.25)
    c.rect(float(p-13),float(q-13),26,26,stroke=1,fill=0)
    line(c,222,97.5,260,97.5,deep,.8)
    line(c,254,101,260,97.5,deep,.8)
    line(c,254,94,260,97.5,deep,.8)
    c.saveState()
    path=c.beginPath();path.rect(276,13.5,168,168)
    c.clipPath(path,stroke=0,fill=0)
    scale=s*F(168,26)
    picture(360-scale*mid,F(195,2)-scale*midy,scale,False)
    c.restoreState()
    c.setLineWidth(1.0)
    c.setStrokeColor(HexColor(deep));c.rect(276,13.5,168,168,stroke=1,fill=0)
    for xx,yy,num in [(312,165,n(i,j-1)),(400,116,n(i,j)),(312,81,n(i-1,j-1)),(400,29,n(i-1,j))]:
        label(c,xx,yy,str(num))
    c.showPage();c.save()


if __name__=='__main__':
    row();grid()
