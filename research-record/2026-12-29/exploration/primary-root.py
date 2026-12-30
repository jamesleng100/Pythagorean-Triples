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
sub('The complement consists of aperiodic phases',r'Denote by $\mathscr F$',r"""The complement consists of aperiodic phases
(cf.~\cite[Proposition 4.1]{Fr}). Indeed a nonvanishing
normalized sum on a residue class would give a Dirichlet
twist with nonzero limiting mean along a subsequence,
by dividing out the common divisor and expanding on units.
Lemma~\ref{lem:scalartwist} below then gives \eqref{eq:pret}.
""")
sub(r'For each $\xi\in\widehat G$ and Dirichlet character $\chi$,',r'Extend the exponents additively',r"""Take pointwise limits of $v_N$ on a subsequence and apply
Lemma~\ref{lem:scalartwist} simultaneously to
$f_N=\xi\circ v_N$ for all $\xi\in\widehat G$ and all
Dirichlet twists, by countability and diagonal extraction.
For the $\xi$ giving some nonzero limit $B$, the exponents
are independent of the twist and respect every integral
relation among these $\xi$. Indeed multiply the prime
approximations and use uniqueness.
""")
sub(r'Use the one-dimensional argument in Lemma~\ref{lem:torusdrift}',r'This gives a constant limit density',r"""Apply Lemma~\ref{lem:scalartwist} on any subsequence, passing
to a further subsequence for all fixed Dirichlet twists.
A nonzero $B$ requires exponent zero and principal twist.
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
sub(r'\subsection{An additive test}',r'\subsection{Principal units}',insert('primary-additive.tex'))
sub(r'\paragraph{The induction for part 1.}',r'\subsection{The global conclusion}',insert('primary-minimal.tex').split(r'\smallskip\noindent\emph{Part 2.}')[0]+'\\end{proof}\n\n')
sub(r'Split the support of $b$ up to $CN$ into a fixed set',r'The fixed profile,',r"""Split the support of $b$ up to $CN$ into the part lying
in a fixed set of finite reciprocal sum and a remainder whose
minimum tends to infinity. Use the fixed exceptional set above.
""")
sys.stdout.write(s)
