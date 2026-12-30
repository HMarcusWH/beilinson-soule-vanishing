"""Create the vector diagram of the two dual comparisons with ReportLab.
Run python draw_path.py from the TeX source directory.
"""
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor

navy = HexColor("#14314a")
green = HexColor("#006a68")
grey = HexColor("#516777")
ice = HexColor("#eff7f5")
paper = HexColor("#ffffff")
c = Canvas("path.pdf", pagesize=(435, 88), invariant=1)
c.setTitle("Two three-row comparisons")
c.setAuthor("Research notes")
xs = [34, 123, 212, 301, 390]
y = 42
for i in [0, 2]:
    c.setLineWidth(0.65)
    c.setStrokeColor(grey)
    c.line(xs[i]+2, 65, xs[i+2]-2, 65)
    c.line(xs[i]+2, 65, xs[i]+2, 61)
    c.line(xs[i+2]-2, 65, xs[i+2]-2, 61)
    c.setFillColor(grey)
    c.setFont("Helvetica", 9.0)
    c.drawCentredString(xs[i+1], 72, ("First comparison", "Second comparison")[i//2])
for i in range(4):
    a, b = xs[i], xs[i+1]
    c.setLineWidth(1)
    c.setStrokeColor(navy)
    c.line(a, y, b, y)
    c.setFillColor(grey)
    c.setFont("Helvetica", 8.3)
    c.drawCentredString((a+b)*.5+(0, -3, 0, -4)[i], y+4.5, "+"+str(i+1))
for i, a in enumerate(xs):
    w = (34, 43, 52, 62, 72)[i]
    c.setLineWidth(0.9)
    c.setStrokeColor(green if i%2 else navy)
    c.setFillColor(ice if i%2 else navy)
    c.roundRect(a-w/2, y-10, w, 20, 3, stroke=1, fill=1)
    c.setFillColor(green if i%2 else paper)
    c.setFont("Helvetica-Bold", 9.4)
    c.drawCentredString(a, y-3.1, "{"+", ".join(str(j) for j in range(i+1))+"}")
    c.setFillColor(green if i%2 else navy)
    c.setFont("Helvetica", 8.8)
    c.drawCentredString(a, 14, ("Singleton", "Pentad", "Cancellation", "Pentad", "Full set")[i])
c.showPage()
c.save()
