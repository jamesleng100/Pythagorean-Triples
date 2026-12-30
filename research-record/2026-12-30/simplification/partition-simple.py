"""Assemble a standalone LaTeX manuscript. No external TeX inputs remain."""
from pathlib import Path
import re

folder = Path(__file__).resolve().parent
root = folder.parents[1]
text = (root / "inverse-colours.tex").read_text()
lines = text.splitlines()

def fragment(a, b):
    return '\n'.join(lines[a-1:b])+'\n'

def pc(name):
    return (folder/f'pc-{name}.tex').read_text().rstrip()+'\n\n'

def section(a,b):
    i = text.index(a)
    return text[i:text.index(b,i+1)]

def replace(t, x, y):
    assert x in t,x
    return t.replace(x,y)

def bib(t):
    keys = set()
    for s in re.findall(r'\\cite(?:\[.*?\])?\{([^}]+)\}',t):
        keys.update(s.split(','))
    b = r'\begin{thebibliography}{99}'+'\n'+r'\raggedright'+'\n'
    for item in text.split(r'\bibitem{')[1:]:
        key=item.split('}',1)[0]
        if key in keys:
            keys.remove(key)
            b+=r'\bibitem{'+item.split(r'\end{thebibliography}')[0].rstrip()+'\n\n'
    assert not keys,keys
    return b+r'\end{thebibliography}'+'\n'+r'\end{document}'+'\n'

def proof():
    s = fragment(1,31).replace('A weighted inverse theorem for Pythagorean triples',
                       'Partition regularity of Pythagorean triples via a weighted inverse theorem')
    s += pc('intro')+fragment(51,79)+pc('outline')
    s += fragment(126,254)+fragment(260,442)+pc('weight')+fragment(567,801)+fragment(803,1509)
    s += fragment(3620,3648)+fragment(3817,4117)
    s += fragment(1681,1816) + r'''\begin{lemma}\label{lem:fixedatom}
Let $\eta:D\to A$ be a homomorphism. Suppose the largest atom of
the law of $\eta(n)$ on $[N]$ has mass bounded away from zero along
a subsequence. Then $\eta$ has the finite-value property.
\end{lemma}
\begin{proof}
Use Lemma~\ref{lem:finiteatom}, taking a pointwise subsequential
limit of subgroup membership on $\eta(D)$. The limit subgroup
retains the size bound, and Fatou gives the assertion.
\end{proof}

'''+fragment(1859,1888)+pc('atom')+pc('scalar')
    s += fragment(2286,3315)+fragment(4175,4177)
    s += r'''For Lemma~\ref{lem:pcfield} we need a result for fixed
homomorphisms. We allow both the multiplicative function and
the coefficients to vary.
''' + fragment(4180,4237)
    s += r'''is $o(N^2)$. In particular a fixed homomorphism into the
multiplicative group of a field of characteristic $\ell$ giving
such a relation on a set of positive upper triangular density has
the finite-value property.
''' + fragment(4239,4278) + fragment(4280,4835)
    s += pc('operators')+pc('defect')+fragment(1510,1516)+fragment(1522,1530)
    s += r'''By Lemma~\ref{lem:pcatom}, an atom at any of the three
ratios would force $\eta$ to be finite on compact windows of
some $H_i$. Thus its image on rationals supported on primes
above $i$ is finitely generated, by subdivision of logarithms
as in Lemma~\ref{lem:pcgenuine}. The remaining primes contribute
only finitely many generators, and bounded exponent then implies
finiteness. The conditional assertion follows directly from
\eqref{eq:pccompact}.
''' + fragment(1551,1680)
    s += pc('kernel')+pc('end')+fragment(4935,4970)
    s += bib(s)
    return s

def polish(s):
    s = re.sub(r'^% .*?\n','',s,flags=re.M)
    s = re.sub(r'\n\n\n+',r'\n\n',s)
    return s

if __name__=="__main__":
    result = polish(proof())
    labels = re.findall(r'\\label\{([^}]+)\}',result)
    refs = set(re.findall(r'\\(?:eqref|ref|pageref)\{([^}]+)\}',result))
    print('Unresolved',sorted(refs-set(labels)))
    print('Duplicate',sorted({k for k in labels if labels.count(k)>1}))
    print(len(result.splitlines()),'lines')
    (folder/'partition-simple.tex').write_text(result)

