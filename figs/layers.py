"""Figure 2. Affine drawings of the two triangles with exact geometric coordinates."""
from pathlib import Path
from fractions import Fraction as F
import os
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont

here=Path(__file__).resolve().parent
fonts=Path(os.environ.get('FW_PTFONT_DIR','.'))
for face,style in zip(('regular','bold','italic'),('Regular','Bold','Italic')):
    pdfmetrics.registerFont(TTFont(face,str(fonts/('PT_Sans-Web-'+style+'.ttf'))))
W,H=436,148
c=Canvas(str(here/'layers.pdf'),pagesize=(W,H),initialFontName='regular',invariant=1,pageCompression=1)
c.setAuthor('Anton Standrik')
c.setSubject('Original illustration, CC BY 4.0')
c.setTitle('A segment and a region of exact hits on two triangles')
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
c.setLineCap(1)
c.setLineJoin(1)
def arrow(a,b,col=navy):
    from math import hypot
    x,y=a; r,s=b
    dx,dy=r-x,s-y;length=hypot(dx,dy)
    u,v=dx/length,dy/length
    tip=(r-u*4,s-v*4)
    path([a,tip],col,1.0)
    path([tip,(r-u*10+v*2.5,s-v*10-u*2.5),(r-u*10-v*2.5,s-v*10+u*2.5)],fill=col)
text(109,134,'a   Only the bottom edge succeeds',ink,'bold',10.35,True)
text(326,134,'b   Two steps from a region',ink,'bold',10.35,True)
path([(217,7),(217,143)],light,.45)
def P(x,y):return 107+79*float(x),24+79*float(y)
def Q(x,y):return 320+47*float(x),24+47*float(y-1)
def tri(fn,Y,H):
    vertices=[fn(-1,Y),fn(1,Y),fn(0,H)]
    path(vertices,fill='#F1F5F7')
    path(vertices+[vertices[0]],ink,.9)
    for a in vertices:dot(*a,ink,2.1)
    text(vertices[0][0],8,'(−1, '+str(Y)+')',axis,'regular',8.8,True)
    text(vertices[1][0],8,'(1, '+str(Y)+')',axis,'regular',8.8,True)
tri(P,0,1)
path([P(-1,0),P(1,0)],teal,2.55);dot(*P(-1,0),teal,2.3);dot(*P(1,0),teal,2.3)
dot(*P(0,0),ink,2.65)
text(P(0,0)[0],8,'c = (0, 0)',ink,'bold',8.7,True)
text(107,111,'(0, 1)',axis,'regular',8.8,True)
text(107,54,'No finite hit',axis,'regular',9.2,True)
text(107,33,'One step except at c',teal,'bold',8.7,True)
tri(Q,1,3)
path([Q(-F(1,3),F(7,3)),Q(0,2),Q(F(1,3),F(7,3)),Q(0,3)],fill='#9BD7C8')
path([Q(-F(1,3),F(7,3)),Q(0,2),Q(F(1,3),F(7,3))],teal,.79)
path([Q(-F(1,3),F(7,3)),Q(0,3),Q(F(1,3),F(7,3))],ink,.9)
text(312,115,'(0, 3)',axis,'regular',8.8,False,True)
dot(*Q(0,3),ink,2.1)
S=Q(F(1,8),F(5,2))
arrow(S,Q(-1,1),rust)
arrow(Q(-1,1),Q(0,1),rust)
dot(*S,rust,2.2)
dot(*Q(-1,1),rust,2.5)
dot(*Q(0,1),ink,2.65)
path([(S[0]+2,S[1]+2),(S[0]+21,S[1]+7),(S[0]+27,S[1]+7)],rust,.62)
text(S[0]+30,S[1]+4,'(1/8, 5/2)',rust,'bold',8.7)
text(320,8,'c = (0, 1)',ink,'bold',8.6,True)
text(248,76,'Full step',rust,'bold',8.8,True)
path([(263,73),(285,56),(298,56)],rust,.5)
c.showPage()
c.save()
