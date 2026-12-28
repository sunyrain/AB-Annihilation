"""Match the two manuscripts, TeX, PDF and saved interval output.

Optional packaging check, independent of python-flint. Tested with PyMuPDF
1.28.0. For the underlying analytic and interval tests run verify.py and
check_physical.py. A valid check here confirms only reporting consistency.
"""
from fractions import Fraction as Q
from pathlib import Path
import re
import pymupdf as pdf

if not __debug__:
    raise RuntimeError("Assertions required")
base=Path(__file__).resolve().parent
def read(name):return (base/name).read_text(encoding="utf-8-sig").replace("−","-")
logs=read("certificate.log").splitlines()
physical=read("physical.log")
english=read("Finite-Contrast.md")
chinese=read("三维有限对比增补.md")
tex=read("AB-projection-addendum.tex")
paper=pdf.open(base/"AB-projection-addendum.pdf")
text="\n".join(p.get_text() for p in paper).replace("−","-")
assert len(paper)==15 and paper.metadata["author"]=="Jiangjie Qiu"
assert "OpenAI Codex" in text and "Awaiting independent mathematical review" in text
assert "python -B verify.py --budget" in text
assert all(f"10.5281/zenodo.{i}" in text for i in (25314881,25628189))
assert all(0<b[0] and b[2]<p.rect.width and b[1]>=0 and b[3]<=p.rect.height
           for p in paper for b in p.get_text("blocks"))
assert "PASS endpoint inequalities" in logs[-1]
assert "PASS independent low-order" in physical
print("PASS on PDF page boxes, author, review status, dependencies, command and disclosure.")
def decimals(txt):return set(re.findall(r"\d*\.\d{3,}",txt))
for other in (tex,text):
    assert decimals(english)<=decimals(other),(decimals(english)-decimals(other))
print("English manuscript, TeX and PDF share",len(decimals(english)),"distinct long decimal values.")
def row(label):
    entries=[s for s in logs if s.startswith(label)]
    assert len(entries)==1,(label,len(entries))
    return [(Q(a)-Q(b),Q(a)+Q(b)) for a,b in re.findall(r"\[([-.0-9e]+) \+/- ([-.0-9e]+)\]",entries[0])]
count=0
def check(label,rule):
    global count
    vals=row(label)
    for i,arg in enumerate(rule.split()):
        if arg=="_":continue
        side,x=arg[0],arg[1:]
        lo,hi=vals[i]
        assert (hi<Q(x) if side=="<" else lo>Q(x)),(label,side,x,lo,hi)
        if len(x)>2:
            for field in (english,tex,text):
                assert x.lstrip("-") in field,(label,x)
        count+=1

check("Hdefect","<1.59393 <2.35173 <1.83662")
check("dPX","<1.16677 <1.11688 <.52320 <1.19003")
check("Tails of P","<.001356 <.012405 <.002276 <.000273")
check("Tail weighted","<.000110474 <.563005 <.555579")
check("Norm P","<.42386 <.57610 >.20424")
check("mean of zero",">.83811 <.83829")
check("trace 0 low","<.04137738 <.00061419 <.025069 <.039138 <.000110474")
check("trace norm 0","_ <.206594")
check("trace norm 1","_ <.80009")
check("trace norm 2","_ <.80968")
check("mixed P","<-.27207 <.96415")
check("A interval",">.243941 <.245027")
check("B errors","<.00015218 <.00042800 <.00047110")
check("B interval without",">-.066157")
check("B interval [",">-.064016 <-.061911")
check("kappa interval",">.179925 <.183116")
check("Crossing derivative","<.05977 _ _ <1.99793")
check("variance, trace",">.03910257")
check("variance, trace","<.03910258")
check("clipping","<.00907669")
check("uncut quadratic variance","<.00488654")
check("lower [",">.6684436 >.4853859 >.3805712 >0 >.2910551 >0")
check("upper [","<.6687778 <.4862824 <.3827598 <.3260955 <.3011432 <.3019600")
check("dm e0","_ _ _ _ >.242264")
cuts="1 3 5 7 11 15 23 31 47 63 95 127".split()
values=".37776 .44923 .47587 .49065 .50732 .51686 .52786 .53428 .54176 .54616 .55133 .55439".split()
weights="179 163 122 102 85 71 60 50 42 35 30 25".split()
for i,value in zip(cuts,values):
    check("Projected SY, SP through "+i+" ",">"+value)
    assert value in chinese
for part in (cuts,values,weights):
    for a in (0,6):assert "\n".join(part[a:a+6]) in text
print("PASS on",count,"directed comparisons against the printed Arb intervals and all 12 projection rows.")
for label,targets in [("B additions",("-.0002099794","-.0004529974"))]:
    for (lo,hi),x in zip(row(label),targets):
        assert abs(Q(x)-lo)<Q("5e-11") and abs(Q(x)-hi)<Q("5e-11")
def table(markdown):
    return [tuple(map(int,l.strip("|").split("|"))) for l in markdown.splitlines()
            if re.match(r"^\|\d+\|\d+\|",l)]
rows=table(english)
assert len(rows)==12 and rows==table(chinese)
for entry in rows:
    n,*costs,total,prior,direct=entry
    assert len(costs)==5 and sum(costs)==total
    g=Q(242264-64016,10**6)-Q(5,32)-Q(total,n*10**6)-Q(85,1000*n*n)
    d=g-Q(66157-64016,10**6)
    match=[s for s in logs if s.startswith("n "+str(n)+" ")]
    assert len(match)==1
    parts=match[0].split()
    assert tuple(map(int,parts[1:8]+parts[-2:]))==entry
    assert Q(parts[9])==g and g*10**6//1==prior and d*10**6//1==direct
    assert "\n".join(map(str,entry)) in text
    assert " & ".join("$"+str(v)+"$" for v in entry) in tex
    if n==25:assert g==Q(103,625000)>Q(16,10**5)
    if n==27:assert d>Q(47,10**5)
    if n==24:assert g<0
    if n==26:assert d<0
    print("PASS n",n,"with prior rectangle",g,"without",d)
print("PASS on all 108 endpoint-table entries in both manuscripts, TeX and extracted PDF against the saved log.")
print("This reporting check does not prove the mathematics or recompute the integral rows.")
