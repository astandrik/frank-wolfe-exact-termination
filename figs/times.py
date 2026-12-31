"""Figure 1. Only the rendering uses floating point, never the vertex comparisons."""
from pathlib import Path
from math import log
import json, os
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont

here=Path(__file__).resolve().parent
fonts=Path(os.environ.get('FW_PTFONT_DIR','.'))
for face,style in zip(('regular','bold','italic'),('Regular','Bold','Italic')):
    pdfmetrics.registerFont(TTFont(face,str(fonts/('PT_Sans-Web-'+style+'.ttf'))))
data=json.loads((here.parent/'data/tetrahedron.json').read_text())
tracks=json.loads((here.parent/'data/trace.json').read_text())
times={r['k']:r['T'] for r in data['cases']}
W,H=436,191
c=Canvas(str(here/'times.pdf'),pagesize=(W,H),initialFontName='regular',invariant=1,pageCompression=1)
c.setAuthor('Anton Standrik')
c.setSubject('Original illustration, CC BY 4.0')
c.setTitle('First hits and relative objective gaps on a fixed tetrahedron')
ink='#183647'; axis='#496272'; light='#d8e1e6'; navy='#164C78'
teal='#006A60'; rust='#AA4523'; slate='#635588'; soft='#DCEBE8'
def text(x,y,txt,col=ink,font='regular',size=9,center=False,right=False):
    n=pdfmetrics.stringWidth(txt,font,size)
    x=x-(n/2 if center else n if right else 0)
    assert x>0 and x+n<W and 2<y<H-4,(txt,x,y)
    c.setFillColor(HexColor(col))
    c.setFont(font,size);c.drawString(x,y,txt)
def path(points,col=axis,width=.64,ds=(),fill=None):
    p=c.beginPath();p.moveTo(*points[0])
    for a,b in points[1:]:p.lineTo(a,b)
    c.setLineWidth(width);c.setDash(list(ds));c.setStrokeColor(HexColor(col))
    if fill:p.close();c.setFillColor(HexColor(fill))
    c.drawPath(p,stroke=not fill,fill=bool(fill))
    c.setDash([])
def dot(x,y,col,r=1.7):
    c.setFillColor(HexColor(col));c.circle(x,y,r,fill=1,stroke=0)
def frame(xa,xb,xx,yy,xscale,yscale,title,xlbl):
    y0,y1=30,156
    X=lambda x:xa+(xb-xa)*x/xscale
    Y=lambda y:y0+(y1-y0)*y/yscale
    for y in yy:
        path([(xa,Y(y)),(xb,Y(y))],light,.44)
        text(xa-5,Y(y)-3,('%g'%y),right=True,size=8.5,col=axis)
    for x in xx:
        path([(X(x),y0),(X(x),y1)],light,.44)
        text(X(x),y0-11,str(x),center=True,size=8.5,col=axis)
    path([(xa,y1),(xa,y0),(xb,y0)])
    text(xa,172,title,ink,'bold',10.5)
    text((xa+xb)/2,3.8,xlbl,axis,'regular',9.3,True)
    return X,Y
X,Y=frame(23,200,[0,8,16,24,32],[0,10,20,30,40],34,47,'a   First hitting time T','Start exponent k')
# Gentle envelope between the real lower bound and the upper bound rounded up by one.
lo=lambda k:2+log(1+4*2**k/45)/log(5/3)
hi=lambda k:3+log(1+6*2**k/5)/log(5/3)
grid=[i/4 for i in range(16,129)]
path([(X(k),Y(lo(k))) for k in grid]+[(X(k),Y(hi(k))) for k in reversed(grid)],fill=soft)
for k in range(4,33):
    assert lo(k)<=times[k]<=hi(k)
    dot(X(k),Y(times[k]),teal,1.72)
text(X(2),Y(40),'k = 4 to 32',teal,'bold',8.9)
text(X(2),Y(36),'29 exact times',axis,'regular',8.5)
X,Y=frame(248,427,[0,10,20,30,40],[0,.25,.5,.75,1],46,1.06,
          'b   Objective divided by its initial value','Update i')
specs=[(32,navy,()),(16,teal,(4,1.7)),(8,rust,(2,1.5)),(4,slate,(1.1,1.2))]
for k,col,dash in specs:
    vals=[(l+h)/(2*tracks['scale']) for l,h in tracks['relative_q'][str(k)]]
    assert vals[0]==1 and vals[-1]==0 and len(vals)==times[k]+1
    path([(X(i),Y(y)) for i,y in enumerate(vals)],col,1.17,dash)
    dot(X(times[k]-1),Y(vals[-2]),col,1.95)
    dot(X(times[k]),Y(0),col,1.72)
    tip=times[k]-1
    text(X(tip)+(0 if k!=4 else -3),Y(vals[-2])+(8 if k!=4 else -16),
         'k = '+str(k) if k==32 else str(k),col,'bold',8.5,center=True)
c.showPage()
c.save()
