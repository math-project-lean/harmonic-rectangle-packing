"""Draw the range of measured width bounds in small logarithmic display bins."""
import lzma,math,sys
from pathlib import Path
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor

def build(folder):
    root=Path(folder)
    file=root/'bins.tsv'
    if file.exists(): stream=file.open()
    else: stream=lzma.open(str(file)+'.xz','rt')
    with stream:
        J,M,scale,*_=map(int,next(stream).split())
        vals=[0]*(11*J+1)
        for row in stream:
            j,num,width,*_=map(int,row.split())
            vals[j]=width*j
    count=1100
    levels=[[] for _ in range(count)]
    total=0
    max_at=(0,None)
    for j in range(J,len(vals)):
        total+=vals[j]
        if j>=J+16:total-=vals[j-16]
        if j<J+15: continue
        z=((j-15)/J)**3
        if z>800:break
        f=total/(48*(1<<scale))
        index=min(count-1,int(count*math.log(z)/math.log(800)))
        levels[index].append(f)
        max_at=max(max_at,(f,z))
    c=Canvas('profile.pdf',pagesize=(444,156),invariant=1)
    c.setTitle('Measured load of the initial ordinary rows')
    left=32;right=432;y=24;h=108
    def x(v):return left+(right-left)*math.log(v)/math.log(800)
    def Y(v):return y+h*v
    ink='#17344C';grey='#507581';thin='#C5D8D9';accent='#B6511C';deep='#116861';pale='#7EBEB4'
    def line(x,y,u,v,col,width):
        c.setLineWidth(width); c.setStrokeColor(HexColor(col));c.line(x,y,u,v)
    def note(a,b,t,align='right',col=ink,font='Helvetica',size=8.5):
        c.setFillColor(HexColor(col));c.setFont(font,size)
        f={'right':c.drawRightString,'left':c.drawString,'center':c.drawCentredString}[align]
        f(a,b,t)
    for v in [0,.2,.4,.6,.8]:
        line(left,Y(v),right,Y(v),thin,.4)
        note(left-6,Y(v)-2,str(v),col=grey)
    for v in [1,2,5,10,20,50,100,200,500,800]:
        line(x(v),y,x(v),Y(.87),thin,.34)
        note(x(v),y-12,str(v),'center',grey)
    line(left,Y(.87),right,Y(.87),accent,.9)
    note(26,Y(.87)-2,'0.87',col=accent,font='Helvetica-Bold')
    line(left,y,right,y,ink,.6)
    line(left,y,left,Y(.87),ink,.6)
    note(left,140,'F',align='left',size=11,font='Times-Italic')
    note(left+7,137,'l','left',font='Times-Italic')
    note(right,140,'T / b',align='right',font='Times-Italic',size=10)
    note(right+1,137,'l',align='left',font='Times-Italic')
    pos=None
    for i,vs in enumerate(levels):
        if not vs:continue
        a=left+(i+.5)*(right-left)/count
        line(a,Y(min(vs)),a,Y(max(vs)),pale,.45)
        b=Y(sum(vs)/len(vs))
        if pos is not None: line(*pos,a,b,deep,.72)
        pos=(a,b)
    f,z=max_at
    c.setFillColor(HexColor(accent));c.circle(x(z),Y(f),2.6,stroke=0,fill=1)
    line(x(z),Y(f)+3,x(z)+10,140,accent,.6)
    note(x(z)+13,138,'0.866295',align='left',col=accent,font='Helvetica-Bold')
    c.showPage();c.save()

if __name__=='__main__':
    build(sys.argv[1])
