"""Vector plates computed from the meridian parametrization and Green weight."""
from math import cos, sin, pi, exp, log
from pathlib import Path
import pymupdf as fitz
root=Path(__file__).resolve().parents[1]/'docs'/'figures'
root.mkdir(exist_ok=True)
def rgb(s):return tuple(int(s[i:i+2],16)/255 for i in (0,2,4))
navy,sea,red,rule,grey=[rgb(s) for s in ['13344C','00796E','C25520','D8E4E5','52687B']]
def draw(name):
    global doc,page
    doc=fitz.open()
    page=doc.new_page(width=540,height=246)
    page.draw_rect(page.rect,color=None,fill=rgb('F6F9F8'))
    page.draw_line((270,40),(270,216),color=rule)
def label(x,y,s,size=10,c=navy,bold=False):
    page.insert_text((x,y),s,fontname='hebo' if bold else 'helv',fontsize=size,color=c)
def line(points,c=navy,w=1,d=None):
    page.draw_polyline(points,color=c,width=w,dashes=d)
def done(name):
    doc.save(str(root/(name+'.pdf')),garbage=4,deflate=True,no_new_id=True)
    page.get_pixmap(matrix=fitz.Matrix(2.5,2.5)).save(str(root/(name+'.png')))
    doc.close()
draw('rotation')
label(17,24,'01    Meridian section',12,navy,True)
label(287,24,'02    Rotation about the axis',12,navy,True)
line([(20,202),(248,202)],navy,1.3)
label(205,218,'axis x')
for x,y,r,c in [(135,93,39,red),(135,93,23,sea),(56,71,6,navy),(69,146,6,navy),(207,142,6,navy),(215,69,6,navy)]:
    page.draw_circle((x,y),r,color=c,width=1.7,fill=rgb('E4F3EE') if c==sea else None)
line([(135,93),(135,202)],grey,.9,'[3 3]')
label(121,175,'R',11,grey,True)
label(123,94,'H',10,sea,True)
label(177,100,'O',11,red,True)
label(22,49,'shared disks',9,grey)
line([(51,52),(56,63)],grey,.7)
def point(u,v):
    r=77+24*cos(v)
    return (404+r*cos(u),127+0.51*r*sin(u)-0.86*24*sin(v))
for j in range(16):
    v=2*pi*j/16
    line([point(2*pi*i/180,v) for i in range(181)],sea if j<9 else rgb('91B8B0'),.54)
for j in range(24):
    u=2*pi*j/24
    line([point(u,2*pi*i/90) for i in range(91)],navy,.45)
line([point(pi/4,2*pi*i/100) for i in range(101)],red,2)
line([(404,40),(404,214)],grey,1,'[3 3]')
label(411,49,'x',11,navy,True)
label(286,232,'One central component in 3D',10,grey)
label(19,232,'Nested alternatives, schematic radii',10,grey)
done('rotation')
draw('width')
label(17,24,'01    Three angular modes',12,navy,True)
label(287,24,'02    After weighting',12,navy,True)
for base in (36,306):
    for v in (0,.5,1):
        line([(base,196-132*v),(base+206,196-132*v)],rule,.8)
        label(base-22,199-132*v,str(v),8,grey)
    line([(base,56),(base,196),(base+210,196)],navy,.8)
    line([(base+103,54),(base+103,196)],grey,.65,'[2 2]')
    for i,x in enumerate(('0','L','2L')):label(base+103*i-3,210,x,9)
L=log(7.015586669815619/3.8317059702075125)
for m,c,d in [(1,navy,None),(4,sea,'[5 2]'),(12,red,'[2 2]')]:
    data=[(i/150,exp(-m*L*min(i/150,2-i/150))) for i in range(301)]
    line([(36+103*t,196-132*v) for t,v in data],c,1.7,d)
    line([(306+103*t,196-132*v*exp(m*L*min(t,2-t))) for t,v in data],c,1.5,d)
    label(43+66*([1,4,12].index(m)),46,'m = '+str(m),10,c,True)
label(22,232,'Envelope exp(-m d)',10,grey)
label(291,232,'All three envelopes coincide at 1',10,grey)
label(343,124,'same L, no narrower strip',11,sea,True)
done('width')
