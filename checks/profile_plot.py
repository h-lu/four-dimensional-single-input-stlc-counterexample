"""Draw the exact scaled logarithmic arc with ReportLab. No solver or legacy files."""
import math
from pathlib import Path
from reportlab.pdfgen import canvas
from reportlab.lib.colors import HexColor

root = Path(__file__).resolve().parents[1]
out = root / "figures" / "log-arc.pdf"
out.parent.mkdir(parents=True, exist_ok=True)
doc = canvas.Canvas(str(out), pagesize=(460, 133), invariant=1)
doc.setTitle("Two scaled heights and the scalar input on the outward arc")
doc.setAuthor("")
ink, grid = "#193249", "#dce4e8"
teal, orange = "#006959", "#aa471c"


def label(x, y, msg, size=8, font="Helvetica", align="center", color=ink):
    doc.setFont(font, size)
    doc.setFillColor(HexColor(color))
    method = {"center": doc.drawCentredString, "right": doc.drawRightString,
              "left": doc.drawString}[align]
    method(x, y, msg)


def line(x0, y0, x1, y1, color, width):
    doc.setLineWidth(width)
    doc.setStrokeColor(HexColor(color))
    doc.line(x0, y0, x1, y1)


def panel(left, width, xmax, ymax, xticks, yticks, heading, curves):
    bot, height = 27, 86
    def xy(x, y):
        return left + width*x/xmax, bot+height*y/ymax
    label(left, 121, heading, 9, "Helvetica-Bold", "left")
    for tick in yticks:
        xx, yy = xy(0, tick)
        line(xx, yy, xx+width, yy, grid, 0.5)
        label(xx-5, yy-2.5, f"{tick:g}", align="right")
    for tick in xticks:
        xx, yy = xy(tick, 0)
        line(xx, yy-2.4, xx, yy, ink, .5)
        label(xx, yy-11, f"{tick:g}")
    line(left, bot, left, bot+height, ink, .6)
    line(left, bot, left+width, bot, ink, .6)
    label(left+width/2, 3, "s = log X", 9, "Times-Italic")
    for curve, color, dash in curves:
        doc.setStrokeColor(HexColor(color))
        doc.setLineWidth(1.55)
        doc.setDash(dash)
        path = doc.beginPath()
        for point in range(641):
            t = xmax*point/640
            (path.lineTo if point else path.moveTo)(*xy(t, curve(t)))
        doc.drawPath(path, stroke=1, fill=0)
        doc.setDash([])
    return xy


def rem(t):
    return (16+6*t)**2/4*math.exp(-4.5*t)


def control(t):
    return 1/(1+(34+15*t)*math.exp(-4.5*t))


xy = panel(22, 204, 8, 160, (0, 2, 4, 6, 8), (0, 40, 80, 120, 160),
           "Scaled state and square term",
           [(lambda t: 56+12*t+rem(t), teal, []),
            (lambda t: 24+rem(t), orange, [4, 2])])
label(*xy(5.3, 130), "f", 11, "Times-BoldItalic", color=teal)
label(*xy(6.8, 34), "g", 11, "Times-BoldItalic", color=orange)
xy = panel(268, 182, 2.5, 1, (0, .5, 1, 1.5, 2, 2.5), (0, .25, .5, .75, 1),
           "Scalar control", [(control, ink, [])])
label(*xy(1.4, .72), "u", 11, "Times-BoldItalic")
doc.showPage()
doc.save()
print(out.relative_to(root))
