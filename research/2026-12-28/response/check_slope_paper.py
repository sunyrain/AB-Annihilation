"""Audit the transcription and endpoint arithmetic with exact fractions.

Use Python 3.12 and PyMuPDF. Optionally pass the companion projection
paper's certificate.log as the sole argument. Rerun slope_certificate.py
to recompute the underlying Arb enclosures.
"""
import ast
import re
import sys
from fractions import Fraction as F
from pathlib import Path

import fitz

if not __debug__:
    raise RuntimeError("Keep Python assertions enabled")
root = Path(__file__).resolve().parent
def read(name):
    return (root/name).read_text(encoding="utf-8-sig")
def balls(s):
    return [(F(x)-F(y), F(x)+F(y)) for x,y in re.findall(
        r"\[([0-9.e+-]+) \+/- ([0-9.e+-]+)\]", s)]
def one(lines, prefix):
    target = [l for l in lines if l.startswith(prefix)]
    assert len(target)==1, (prefix, len(target))
    return target[0]
def compact(s):
    return "".join(s.replace("−", "-").split())
def vals(s):
    return re.findall(r"-?\d*\.\d+|-?\d+", s)
def between(s, a, b):
    return s.split(a,1)[1].split(b,1)[0]

tex = read("AB-slope-windows.tex")
cn = read("README.md").replace("−", "-")
log = read("slope.log").splitlines()
src = read("slope_certificate.py")
with fitz.open(root/"AB-slope-windows.pdf") as pdf:
    assert pdf.metadata["author"]=="Jiangjie Qiu"
    pages=[p.get_text().replace("−", "-") for p in pdf]
all_text = "\n".join(pages)
assert "OpenAI Codex" in all_text and "Awaiting independent mathematical review" in all_text
assert "PASS on all slope inequalities" in log[-1]
scale=10**6
cuts = ast.literal_eval(one(src.splitlines(),"cuts=").split("=")[1])
low = ast.literal_eval(between(src, "low=list(map(R,", "))"))
assert len(cuts)==len(low)==12
data = []
for j in (0,6):
    data.extend(str(k) for k in cuts[j:j+6])
    data.extend(low[j:j+6])
assert vals(between(tex,"\\toprule", "\\bottomrule"))==data
assert vals(between(all_text,"[P, §9]","For these cutoffs"))==data
for c, d in zip(cuts,low):
    assert f" {c} | {d} |" in cn
print("PASS: 12 order cutoffs and 12 projected norms agree in code, TeX, PDF and Chinese note.")

# Validate all rounded inputs, if the upstream certificate is supplied.
inputs=[
    ("Norm P,Y, lower mean SP",0,"<",".42386"),
    ("Norm P,Y, lower mean SP",1,"<",".57610"),
    ("Norm P,Y, lower mean SP",2,">",".20424"),
    ("mean of zero slice over mu",0,">",".83811"),
    ("A interval",1,"<",".245027"),
    ("trace norm 1 ",1,"<",".80009"),
    ("trace norm 2 ",1,"<",".80968"),
    ("dPX dXX dV dCS",0,"<","1.16677"),
    ("dPX dXX dV dCS",1,"<","1.11688"),
    ("dPX dXX dV dCS",2,"<",".52320"),
    ("B interval [",0,">","-.064016"),
    ("B interval without prior",0,">","-.066157"),
    ("dm e0 e em gamma",2,"<",".064906"),
    ("dm e0 e em gamma",3,"<",".000416"),
    ("dm e0 e em gamma",4,">",".242264")]
for *_, d in inputs:
    assert all(d in s for s in (tex,compact(all_text),compact(cn),src)), d
print("PASS: 15 scalar constants present in code, TeX, PDF and Chinese note.")
if len(sys.argv)>1:
    prior = Path(sys.argv[1]).read_text(encoding="utf-8-sig").splitlines()
    assert "PASS endpoint inequalities" in prior[-1]
    for c, d in zip(cuts,low):
        inputs.append((f"Projected SY, SP through {c} ",0,">",d))
    for prefix, i, sign, d in inputs:
        x,y=balls(one(prior,prefix))[i]
        assert (x>F(d) if sign==">" else y<F(d)), (prefix,d)
    print("PASS: all 27 input inequalities point outward relative to the projection certificate.")

K, tail = balls(one(log,"K and Y L2"))
assert K[1]<F("5.808") and tail[1]<F(".000064")
bands = [l for l in log if l.startswith("Band radius")]
n_list = [10000,5000,4500,4000,2000,1000,500,450]
assert len(bands)==2*len(n_list)
rows={}
paper=[]
for i,n in enumerate(n_list):
    for j, a in enumerate((F(17,8*n),F(4,n))):
        line=bands[2*i+j]
        (x,y),=balls(line)
        assert x<=a<=y
        weights=list(map(int,line.split("integer weights ")[1].split()))
        assert len(weights)==31 and all(i>=j>0 for i,j in zip(weights,weights[1:]))
    row=list(map(int,one(log,f"row {n} ").split()[2:]))
    costs=row[:6]
    total,lc,old,new,oldgap,newgap=row[6:]
    assert total==sum(costs)
    assert old==356496-total and new==352214-total
    assert (oldgap,newgap)==(old-lc,new-lc)
    enclosure=balls(one(log,f"n {n} costs "))
    assert len(enclosure)==7
    for (x,y),c in zip(enclosure,costs+[lc]):
        assert c-1<x*scale<=y*scale<c
    x,y=enclosure[-1]
    lc_exact=F(5,16)+F(21,128)*((1-F(1,n*n))**(-2)-1)
    assert x<=lc_exact<=y
    assert lc==(312501 if n>=1000 else 312502)
    paper.extend([n]+costs+[total,old,new])
    rows[n]=[old,new,oldgap,newgap]
    line=one(cn.splitlines(),f"| $1/{n}$ |")
    assert [F(v)*scale for v in vals(line)[2:]]==[old,new,lc]
assert list(map(int,vals(between(tex.split("\\toprule")[-1],"\\midrule","\\bottomrule"))))==paper
assert list(map(int,vals(between(all_text,"sum\nwith\nwithout", "Equation (18)"))))==paper
print("PASS: 16 bands, 496 integer weights, 48 Arb upper roundings and 8 rational prediction bounds.")
print("PASS: 80 TeX and PDF table entries, 24 Chinese table bounds and all integer differences.")
for n,f,d,col in ((500,"R",".015",1),(5000,"G",".0014",3),(4500,"G",".0019",2)):
    assert rows[n][col]>2*scale*F(d)
    assert f"{f}(t)-{f}(s)>{d}(t2-s2)(t≤1/{n})" in compact(all_text)
    assert f"{f}(t)-{f}(s)>{d}(t^2-s^2)" in cn
    assert f"$t\\le1/{n}$" in cn
    tline=one([l.strip() for l in tex.splitlines() if "(t\\le1/"+str(n)+")" in l],f+"(t)")
    assert ">"+d+"(t^2-s^2)" in tline
    print("PASS:", f, "endpoint 1/"+str(n), "secant coefficient", d, "margin in slope millionths", rows[n][col]-int(2*scale*F(d)))
assert rows[4000][2]<0 and rows[450][0]<0
print("PASS: the two inconclusive nearby tests have negative lower bounds.")
