import fitz,io
from pathlib import Path
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor
base=fitz.open('paper.pdf')
assert len(base)==11
w,h=base[0].rect.width,base[0].rect.height
buf=io.BytesIO()
c=Canvas(buf,pagesize=(w,h))
for i in range(len(base)):
 c.setFillColor(HexColor('#14314a'));c.setFont('Helvetica-Bold',8)
 c.drawString(71,h-45,'BEILINSON-SOULÉ     /     PROJECTIVE CYCLES')
 c.setFont('Helvetica',8)
 c.drawRightString(w-71,h-45,'FINITE ENLARGEMENT      /      '+str(i+1))
 c.setStrokeColor(HexColor('#87aba9'));c.setLineWidth(.48);c.line(71,h-52,w-71,h-52)
 c.showPage()
c.save()
head=fitz.open(stream=buf.getvalue(),filetype='pdf')
for i,page in enumerate(base):page.show_pdf_page(page.rect,head,i)
base.set_metadata({'title':'Killing projective classes by adjoining one generator','subject':'Higher incidence and simultaneous cancellation'})
out=Path('paper-with-headers.pdf')
base.save(out,garbage=4,deflate=True)
doc=fitz.open(out)
for i,p in enumerate(doc):
 assert min(b[0]for b in p.get_text('blocks'))>60
 assert max(b[2]for b in p.get_text('blocks'))<w-57
 assert max(b[3]for b in p.get_text('blocks'))<781
 p.get_pixmap(matrix=fitz.Matrix(.65,.65)).save(f'review{i}.png')
