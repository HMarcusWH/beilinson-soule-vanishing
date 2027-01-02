"""Rebuild the signed two-dimensional difference used in the paper."""
from pathlib import Path
from reportlab.pdfgen import canvas
from reportlab.lib.colors import HexColor

dst = Path(__file__).with_name("corner.pdf")
c = canvas.Canvas(str(dst), pagesize=(402,134), invariant=1, pageCompression=1)
c.setTitle("Mixed difference at the four ordered lists")
c.setAuthor("Beilinson-Soule vanishing research project")
ink = HexColor("#183551")
green = HexColor("#006862")
grey = HexColor("#455B73")
link = HexColor("#7C94A7")
def center(x, y, msg, font, size, color):
    c.setFont(font,size)
    c.setFillColor(color)
    c.drawCentredString(x,y,msg)

c.setStrokeColor(link)
c.setLineWidth(.85)
for y in [29,105]:
    c.line(133, y, 269, y)
for x in [68,334]:
    c.line(x, 52, x, 82)
center(201,112,"change row 1","Helvetica",8.7,grey)
center(201,36,"change row 1","Helvetica",8.7,grey)
for x in (68,334):
    c.setFillColorRGB(1,1,1)
    c.rect(x-31,59,62,15,stroke=0,fill=1)
    center(x,64,"change row 2","Helvetica",8.5,grey)

for x,y,s,coords,comment,primary in [
    (68,105,"+",r"(1, 0)    (0, 1)","original value",True),
    (334,105,"-",r"(-2, 0)    (0, 1)","zero by swap 1",False),
    (68,29,"-",r"(1, 0)    (0, -3)","zero by swap 2",False),
    (334,29,"+",r"(-2, 0)    (0, -3)","zero by either swap",False)
]:
    face = green if primary else grey
    c.setStrokeColor(face if primary else link)
    c.setFillColor(HexColor("#EAF6F3" if primary else "#F5F7FB"))
    c.roundRect(x-65,y-22.5,130,45,4.5,stroke=1,fill=1)
    c.setFillColor(face)
    c.circle(x-49,y,8.5,stroke=0,fill=1)
    center(x-49,y-3.8,s,"Helvetica-Bold",13,HexColor("#FFFFFF"))
    center(x+10,y+3,coords,"Times-Roman",11.6,ink)
    center(x+10,y-11,comment,"Helvetica-Bold" if primary else "Helvetica",9,face)
center(201,63,"sum = 0","Times-Italic",12,ink)
c.showPage()
c.save()
