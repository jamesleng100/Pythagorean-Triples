"""Optional dry-run integration on primary-root.py or primary-scale.py output."""
import sys
from pathlib import Path
s = sys.stdin.read()
def replace(start,end,new):
    global s
    i = s.index(start)
    j = s.index(end,i)
    s = s[:i] + new.strip() + '\n' + s[j:]
def get(name):
    return Path(__file__).with_name('review-' + name + '.tex').read_text()
def between(doc,start,end):
    a = doc.index(start)
    return doc[a:doc.index(end,a)].strip()
scale = get('scales-elementary')
red = get('analytic-reduction')
replace('For fixed $h$ and any fixed finite list',r'\begin{lemma}\label{lem:finiteatom}',
    between(scale,'We use one elementary observation.', '% Replace'))
replace('The exponent and character are unique up to agreement off', 'In particular if $f(p)$',
    scale[scale.index(r'For $t\ne0$'):])
s = s.replace('by the prime number theorem in progressions, so give',
    r'by the observation after Lemma~\ref{lem:scalartwist}, so give')
s = s.replace('into a fixed set of finite\nreciprocal sum and a set with minimum',
    'into the part in a fixed set of finite\nreciprocal sum and a remainder with minimum')
replace('The complement consists of aperiodic phases', r'Denote by $\mathscr F$', r"""
The complement consists of aperiodic phases
(cf.~\cite[Proposition 4.1]{Fr}). Indeed a nonvanishing normalized
sum on a residue class yields a Dirichlet twist with nonzero
limiting mean on a subsequence, after dividing out a common
divisor and expanding in characters on the units. Thus
Lemma~\ref{lem:scalartwist} below gives \eqref{eq:pret}.
""")
replace('For the factor\nassertion, Frantzikinakis',r'Similarly write $\mathcal F$',
    between(red,'We recall the argument','% Replace'))
replace('Apply Frantzikinakis--Klurman--Moreira',r'\begin{proof}[Proof of Theorem~\ref{thm:mixed}]',
    between(red,'This is Frantzikinakis--Klurman--Moreira','% Optional elementary'))
s=s.replace('using primes\n$1\\bmod4$. On an enclosing',r'''using primes
$1\bmod4$. Indeed $L(\sigma,\chi_{-4})$ has positive limit
at one by the alternating series. The Euler product of
$\zeta(\sigma)L(\sigma,\chi_{-4})$ therefore diverges at one,
while its factors away from $1\bmod4$ have bounded product.
On an enclosing''')
s=s.replace(r'Fix pairwise nonproportional integral linear forms $L_i$ in two',
    r'Fix $d\ge3$ pairwise nonproportional integral linear forms $L_i$ in two')
sys.stdout.write(s)
