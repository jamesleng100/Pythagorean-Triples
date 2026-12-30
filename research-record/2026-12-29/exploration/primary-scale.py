from pathlib import Path
import sys
s=sys.stdin.read()
def insert(name):
    return Path(__file__).with_name(name).read_text()+'\n'
def sub(a,b,w):
    global s
    i=s.index(a)
    j=s.index(b,i)
    s=s[:i]+w+s[j:]
sub(r'\begin{lemma}\label{lem:finiteatom}',r'\begin{lemma}\label{lem:fixedatom}',insert('primary-scale.tex'))
sub(r'Uniqueness of the exponent follows on killing',r'The differences of the compact set','')
sub(r'\item If all $f_i$ satisfy', r'then for any such weight',r"""\item If on every fixed residue class the sums of each phase
on all subintervals agree up to $o(N)$ with the number of
terms times its own average on that class in $[\lfloor CN\rfloor]$,
""")
sub(r'To verify the condition under \eqref{eq:ldbounded}',r'\end{proof}','')
sub(r'Write $e(y)=e^{2\pi i y}$. On a further subsequence',r'Restrict $x$ to a closed interior polygon',insert('primary-joint.tex'))
s=s.replace('jQ=A+','Q=A+').replace(r'\cdot\kappa_N',r'\cdot\kappa').replace(r'vector $jw(L_i(z))$',r'vector $w(L_i(z))$').replace(r'after subtracting $jB_N$ determines $jQ$',r'after subtracting $B_N$ determines $Q$').replace(r'using $jB_N$ modulo',r'using $B_N$ modulo')
s=s.replace(r'$\sum_{p\in S_N}1/p\ll1$ and $\min S_N\to\infty$',r'$\min S_N\to\infty$')
sub(r'Put $f_i=\chi_i\circ U_i$. Each phase satisfies',r'\end{proof}',r"""Each tested phase is eventually one on every fixed prime.
Thus by Lemma~\ref{lem:scalartwist} every nonprincipal fixed
Dirichlet twist has mean $o(1)$ up to $yN$ for each fixed $y>0$,
and the untwisted mean differs from the full mean by $o(1)$,
by subsequence extraction. Consequently on each fixed residue
class every interval sum equals the number of terms times the
full mean up to $o(N)$, first dividing out the common divisor
with the modulus and then expanding on the units. The replacement
argument of Lemma~\ref{lem:ldreplace} leaves just the product
of the full means. This works for arbitrary sequences of
tested characters.
""")
s=s.replace(r'\sum_{p\le CN:\ U_N(p)\notin F_N}1/p=O(1).',r'\sup_{B\ge2}\limsup_N\sum_{p\le B:\ U_N(p)\notin F_N}1/p<\infty.')
sub(r'Identify the $F_N$ with $F$ on a subsequence.',r'They form a',r"""Identify the $F_N$ with $F$ along a subsequence. At each fixed
prime assume either $U_N(p)$ is eventually outside this subgroup
or its value stabilizes in $F$. The outside primes have finite
reciprocal sum by hypothesis. On them put $f(p)=1$ and on
the rest take the stabilized value. Call $\xi\in\widehat F$
structured if $\xi(f(p))$ equals a fixed Dirichlet character
off primes of finite reciprocal sum. """)
s=s.replace(r"""of these homomorphisms has prime support of bounded reciprocal
sum up to $CN$. Take $h_p$ lifting $b(p)$.""", r"""of these homomorphisms is eventually trivial at each fixed
prime outside a set of finite reciprocal sum. Take $h_p$
lifting $b(p)$.""")
sub(r'Otherwise fix its restriction $\xi$ to',r'Thus any tuple involving such a',r"""Otherwise take a subsequence with fixed restriction
$\xi$ to $F$ and pointwise limiting phase at all primes.
Away from primes of finite reciprocal sum this limit agrees
with $\xi(f(p))$. Dividing out common divisors and expanding
in Dirichlet characters therefore gives a nonzero twisted limit
in Lemma~\ref{lem:scalartwist}, making $\xi$ structured,
a contradiction. """)
s=s.replace('Together these bounds give a bounded subgroup in $H$ with bounded\nexceptional reciprocal sum, by injectivity','Together these give a bounded subgroup in $H$ with the same\nfixed-cutoff property, by injectivity')
sub(r'Otherwise Lemma~\ref{lem:finiteatom} gives subgroups',r'This proves $(\mathrm S_\ell)$',r"""Indeed otherwise use Lemma~\ref{lem:fixedatom} on an interval
of comparable length, observing that signs at most double the
multiplicity of a nonzero value.
""")
sub(r'\bibitem{BGS}',r'\bibitem{Davis}','')
sub(r'Split the support of $b$ up to $CN$ into a fixed set',r'The fixed profile,',r"""Split the support of $b$ up to $CN$ into the part lying
in a fixed set of finite reciprocal sum and a remainder whose
minimum tends to infinity. Use the fixed exceptional set above.
""")
sys.stdout.write(s)
