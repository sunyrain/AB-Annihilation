"""Draw both README illustrations as SVG with the Python standard library."""
from pathlib import Path
from xml.sax.saxutils import escape

ROOT = Path(__file__).resolve().parent / "figures"
INK, GRAY, TEAL, RED = "#13344b", "#496276", "#00766f", "#bd4e22"
PAPER, RULE = "#f6f9fb", "#b4c8d2"


def label(x, y, text, size=24, color=INK, weight=500):
    return (f'<text x="{x}" y="{y}" font-size="{size}" font-weight="{weight}" '
            f'text-anchor="middle" fill="{color}">{escape(text)}</text>')


def path(d, color, width=2):
    return f'<path d="{d}" stroke="{color}" stroke-width="{width}" fill="none"/>'


def dot(x, y, r, color=TEAL):
    return f'<circle cx="{x}" cy="{y}" r="{r}" fill="{color}"/>'


def arrow(x, y, length, color):
    return [path(f"M{x} {y}h{length}", color, 3),
            path(f"M{x+length-11} {y-9}l11 9-11 9", color, 3)]


def save(name, title, height, body):
    filename = name + ".svg"
    lines = [
        f'<svg xmlns="http://www.w3.org/2000/svg" width="1080" height="{height}" '
        f'viewBox="0 0 1080 {height}" role="img" aria-labelledby="title" xml:lang="en">',
        f'<title id="title">{escape(title)}</title>',
        f'<rect width="1080" height="{height}" fill="{PAPER}"/>',
        '<g font-family="Arial, sans-serif">',
        *body, "</g>", "</svg>"
    ]
    (ROOT / filename).write_text("\n".join(lines) + "\n", encoding="utf-8", newline="\n")


def counts():
    headings = (["Inside the box", "Two pairs annihilate", "One A leaves"])
    # These are inventories, not coordinates. A hollow circle marks the exit.
    panels = [(184, 6, 4), (532, 4, 2), (880, 3, 2)]
    parts = []
    for index, (cx, a, b) in enumerate(panels):
        parts.append(label(cx, 48, headings[index], 27, INK, 600))
        parts.append(f'<rect x="{cx-132}" y="77" width="264" height="134" '
                     f'fill="white" stroke="{RULE}" stroke-width="2" stroke-dasharray="8 5"/>')
        parts.append(label(cx-105, 126, "A", 24, TEAL, 700))
        parts.append(label(cx-105, 180, "B", 24, RED, 700))
        for i in range(a):
            parts.append(dot(cx-69+34*i, 118, 12))
        for i in range(b):
            x = cx-69+34*i
            parts.append(f'<path d="M{x} 157l14 14-14 14-14-14Z" fill="{RED}"/>')
        parts.append(label(cx, 261, f"{a} − {b} = {a-b}", 31, INK, 600))
        if index < 2:
            parts.extend(arrow(cx+149, 144, 50, GRAY))
    parts.append(f'<circle cx="913" cy="118" r="12" fill="none" stroke="{TEAL}" '
                 'stroke-width="2" stroke-dasharray="4 3"/>')
    parts.extend(arrow(934, 118, 92, TEAL))
    parts.append(dot(1048, 118, 12))
    title = ("Annihilation preserves the difference in the box. A boundary crossing changes it.")
    save("counts", title, 296, parts)


def coefficient():
    # A common axis for the prediction and both open endpoints.
    def pos(value):
        return round(84 + 912*(value - 0.15)/0.05, 2)

    p, lo, hi = pos(5/32), pos(0.1712), pos(0.199)
    mid = (lo + hi)/2
    parts = [path("M64 126H1016", RULE, 3)]
    for n in range(150, 201, 5):
        x = pos(n/1000)
        parts.append(path(f"M{x} 126v{14 if n % 10 == 0 else 8}", GRAY))
        if n % 10 == 0:
            parts.append(label(x, 171, f"{n/1000:.2f}", 21, GRAY))
    parts.extend([
        label(p, 40, "Lee–Cardy", 24, RED, 600),
        label(p, 76, "5/32 = 0.15625", 26, INK, 600),
        path(f"M{p} 89V126", RED), dot(p, 126, 9, RED),
        label(mid, 40, "Certified interval", 24, TEAL, 600),
        label(mid, 76, "0.1712 < κ < 0.199", 26, INK, 600),
        path(f"M{lo} 126H{hi}", TEAL, 8),
        path(f"M{lo} 104V126M{hi} 104V126", TEAL),
        *(f'<circle cx="{x}" cy="126" r="9" fill="{PAPER}" stroke="{TEAL}" stroke-width="4"/>'
          for x in (lo, hi)),
        path(f"M{p} 187v12H{lo}v-12", GRAY),
        label((lo+p)/2, 235, "Gap > 0.01495", 24, INK, 600)
    ])
    save("coefficient", "Three-dimensional quadratic coefficient and its gap above 5/32",
         262, parts)


if __name__ == "__main__":
    ROOT.mkdir(exist_ok=True)
    counts()
    coefficient()
