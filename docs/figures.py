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


def save(name, chinese, title, height, body):
    lang = "zh-CN" if chinese else "en"
    filename = name + ("-zh" if chinese else "") + ".svg"
    lines = [
        f'<svg xmlns="http://www.w3.org/2000/svg" width="1080" height="{height}" '
        f'viewBox="0 0 1080 {height}" role="img" aria-labelledby="title" xml:lang="{lang}">',
        f'<title id="title">{escape(title)}</title>',
        f'<rect width="1080" height="{height}" fill="{PAPER}"/>',
        '<g font-family="Arial, Microsoft YaHei, PingFang SC, Noto Sans CJK SC, sans-serif">',
        *body, "</g>", "</svg>"
    ]
    (ROOT / filename).write_text("\n".join(lines) + "\n", encoding="utf-8", newline="\n")


def counts(zh):
    headings = (["盒内初态", "两对粒子湮灭", "一个 A 离开盒子"] if zh else
                ["Inside the box", "Two pairs annihilate", "One A leaves"])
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
    title = ("湮灭保持盒内净数不变，跨界跳跃可以改变净数" if zh else
             "Annihilation preserves the difference in the box. A boundary crossing changes it.")
    save("counts", zh, title, 296, parts)


def coefficient(zh):
    # Map [0.155, 0.161] to a uniform horizontal axis.
    def pos(value):
        return round(90 + 900*(value - 0.155)/0.006, 1)

    p, bound = pos(5/32), pos(0.1595)
    parts = [path("M70 130H1010", RULE, 3)]
    for n in range(155, 162):
        x = pos(n/1000)
        parts.extend([path(f"M{x} 130v11", GRAY),
                      label(x, 172, f"{n/1000:.3f}", 20, GRAY)])
    parts.extend([
        label(p, 43, "Lee–Cardy", 24, RED, 600),
        label(p, 79, "5/32 = 0.15625", 26, INK, 600),
        path(f"M{p} 92V130", RED), dot(p, 130, 9, RED),
        label(bound, 43, "严格下界" if zh else "Strict lower bound", 24, TEAL, 600),
        label(bound, 79, "κ > 0.1595", 26, INK, 600),
        path(f"M{bound} 92V120", TEAL),
        *arrow(bound, 130, 1010-bound, TEAL),
        f'<circle cx="{bound}" cy="130" r="9" fill="{PAPER}" stroke="{TEAL}" stroke-width="4"/>',
        path(f"M{p} 186v11H{bound}v-11", GRAY),
        label((bound+p)/2, 233, "0.1595 − 5/32 = 0.00325", 24, INK, 600)
    ])
    save("coefficient", zh, "三维二次项系数" if zh else "Quadratic coefficient in dimension three",
         262, parts)


if __name__ == "__main__":
    ROOT.mkdir(exist_ok=True)
    for chinese in (False, True):
        counts(chinese)
        coefficient(chinese)
