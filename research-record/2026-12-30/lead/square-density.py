"""Assemble the standalone draft. This script is not needed to compile the TeX."""
import re, sys
from pathlib import Path

lead=Path('exploration/lead-dec30')
simple=Path('exploration/simplification-dec30')
src=Path("inverse-colours.tex").read_text()
def lines(a,b):
    return "\n".join(src.splitlines()[a-1:b])+"\n"
def part(a,b):
    i=src.index(a)
    return src[i:src.index(b,i+1)]
def ac(name):
    return (lead/('ac-'+name+'.tex')).read_text()
def rr(name):
    return (simple/('rr-short-'+name+'.tex')).read_text()
def between(t,a,b,new=''):
    i=t.index(a)
    return t[:i]+new+t[t.index(b,i+1):]
def repl(t,a,b):
    assert a in t,a
    return t.replace(a,b)
def clean(t):
    t=re.sub(r"^% [^\n]*\n","",t,flags=re.M)
    return re.sub(r'\n\n\n+',r'\n\n',t)
def write(name,body):
    refs=set()
    for block in re.findall(r'\\cite(?:\[.*?\])?\{([^}]+)\}',body):
        refs.update(block.split(','))
    bib=r"""\begin{thebibliography}{99}
"""
    for item in src.split('\\bibitem{')[1:]:
        key=item.split('}',1)[0]
        if key in refs:
            bib+='\\bibitem{'+item.split('\\end{thebibliography}')[0].rstrip()+'\n\n'
            refs.remove(key)
    assert not refs,refs
    body+='\n'+bib+'\\end{thebibliography}\n\\end{document}\n'
    body=clean(body)
    used=set(re.findall(r'\\(?:eqref|ref|pageref)\{([^}]+)\}',body))
    labels=re.findall(r'\\label\{([^}]+)\}',body)
    print("Unresolved",sorted(used-set(labels)))
    print("Duplicate",sorted({x for x in labels if labels.count(x)>1}))
    print("Internal citations",[l.strip() for l in body.splitlines() if '[K]' in l or 'github.com/jamesleng' in l or '.tex}' in l][:12])
    print('Length',len(body),len(body.splitlines()))
    Path(name+'.tex').write_text(body)
def common(title):
    pre=src[:src.index(r"\begin{document}")]
    pre=pre.replace("A weighted inverse theorem for Pythagorean triples",title)
    macros=rr('intro').split(r'\newcommand{\F}',1)[1].split(r'\title{',1)[0]
    return pre+"\n"+r"\newcommand{\F}"+macros+r"""
\begin{document}
\maketitle
"""
def mixed():
    a=lines(126,442)
    a=between(a,"For comparison, the prime approximation",r"\subsection{An elementary concentration",r"""For a related use of prime approximation in a single class of
multiplicative phases see Davis and OpenAI Codex~\cite{Davis}.
We include all the estimates needed here.

""")
    return a
def weights():
    a=rr('intro')
    a=a[a.index(r'\section{The weighted law}'):]
    a=between(a,r'\section{The weighted law}',r'The characters in',r"""\section{Keeping finitely many local slopes free}\label{sec:weighted}

We use two independent blocks of primes, following
Leng~\cite{Leng}, and also vary the slopes at the small primes.
Write $j$ for the cutoff for these primes.
""")
    a=repl(a,'of\n[K], Section 3, $Q=',',\n$Q=')
    a=a.replace('$ ,\n$Q=','$,\n$Q=')
    a=repl(a,'By [K], Section 2, fixed-grid cancellation',r'By Theorem~\ref{thm:mixed}, fixed-grid cancellation')
    a=repl(a,'[K], Lemma 2.3',r'Lemma~\ref{lem:conc}')
    a=repl(a,'as in [K], Section 3.',r'''as follows.
For fixed local slopes and residue choices replace the first leg
vector by its conditional expectation over the second block,
and conversely for the second leg. The preceding character estimates
give a vanishing mean squared change by the spectral theorem,
since each character value is approximable by a function independent
of the block being averaged. These conditional expectations preserve
the uniform bounds. The remaining two vectors use independent blocks
given the low data, so the integrated product equals that of their
means. One can first use finitely many small boxes for the low data
and then refine, or realize the original local choices using their
full infinite precision and reduce them at each cutoff. The real
coordinate is handled by sectors and continuity of the real powers.
This proves the assertion for the two spectral operators.''')
    a=repl(a,r'Write $q_\Lo,q_\Hi$',ac('factor')+r'Write $q_\Lo,q_\Hi$')
    a=repl(a,r'\begin{lemma}\label{lem:ssmixed}',ac('limits')+r'\begin{lemma}\label{lem:ssmixed}')
    b=rr('places').replace('[K], Section 2',r'Section~\ref{sec:mixed}').replace('[K], Lemma 2.3',r'Lemma~\ref{lem:conc}')
    return a+b
def arithmetic():
    first=lines(1681,1888)
    first=first[:first.index(r'For every homomorphism $h:D\to G$')] if r'For every homomorphism $h:D\to G$' in first else first
    assert first.rstrip().endswith(r'\end{proof}')
    return (first+ac('atom')+ac('scalar')+lines(2286,3315)+lines(4175,4835)
           +ac('uniform')+ac('genuine')+ac('defect')+ac('projective')+ac('kernel'))


if __name__=="__main__" and 'arithmetic' in sys.argv:
    write('build/arith',common("Arithmetic of the local inverse theorem")+mixed()+weights()+arithmetic())


def vst():
    s=Path("exploration/verification-dec30/356-weighted-torsion.tex").read_text()
    s=s.replace(r'cor:torsionratio',r'lem:acprimary')
    s=s.replace("Let $p\\le l\\le j$",r"Write $\alpha=a/c,\beta=b/c$ with positive integers $a,b,c$. Let $p\le l\le j$")
    return s

def tower():
    a=lines(567,576)+lines(599,757)
    a=repl(a,r'and fixed-grid comparison.',r'''and fixed-grid comparison, absorbing the constant factors
$\alpha,\beta$ into the tests when taking a ratio of normalized
times. The same argument holds with a bounded continuous slope
weight, which suffices for disintegration.''')
    b=rr('blocks')
    b=between(b,r'Use the same least factor',r'\begin{theorem}',r"""In the test for the least factor we may equally use two independent
draws of the auxiliary times $q$ of \eqref{eq:ssaux}. In fact
the proof of Lemma~\ref{lem:stationary} gives the same criterion
\eqref{eq:relativeP}. In its second implication a pretentious
kernel now requires only the single representative at the identity,
by \eqref{eq:ssaux}. In its last implication use the vanishing of
the auxiliary averages on the orthogonal complement. For ordinary
pair estimates we continue to use \eqref{eq:M1}.

""")
    b=repl(b,r'module approximation in [K], Section 4,',r'module approximation \eqref{eq:module}')
    b=b.replace(r'the weights used here avoid the ordinary'+'\nscalar inverse theorem.',r'the independent unit residues enter the argument at this step.')
    b+=rr('lift').replace('[K], Section 2',r'Section~\ref{sec:mixed}')+rr('two')
    a=a+b
    a+=r"""
It follows in particular that with $B=\DD(X\mid{\bf0})$,
given $\theta$ and the $B$ point in slot one and the two $\PP$
points in slots two and three, those last two states have
their original product of conditional laws over $\PP$. Also
$M(X|B)$ holds by construction. We next describe the triple
correlation above this base.
"""
    return a

def crossing():
    a=lines(906,1267)+lines(1277,1346)
    a=repl(a,"Thus $p$ records every",r"Thus $p$ records the slopes and every")
    a=repl(a,r'$\mathcal O_J=\sigma(y_j:j\in J)$',r'$\mathcal O_J=\sigma(\theta,y_j:j\in J)$')
    a=repl(a,r'function of the whole row and'+'\n'+r'$q_j$ a function of the whole column.',r'''function of the whole row with its slope,
and $q_j$ a function of the whole column with its slope. The
latter slope is fixed on the chosen component.''')
    a=repl(a,'since all other tests are old and translations commute', 'since slope weights do not involve the states, all other tests are old and translations commute')
    a=repl(a,'the row and column independent given their shared state.',r'''the row (including its slope) and column independent given
their shared state. Here each column marginal is independent of
the outer slope by \eqref{eq:functor}.''')
    return a

def combined():
    return mixed()+weights()+tower()+crossing()
if __name__=="__main__" and 'core' in sys.argv:
    write('build/core',common("The inverse mechanism and arithmetic")+combined()+arithmetic()+vst())


def components():
    a=rr('component')
    first=between(a[:a.index(r'\begin{lemma}')],r'Use the representation construction',r'Write $Y\mid U$',r"""Start Theorem~\ref{thm:representation} with an ergodic $X$ over
$B=\DD(X\mid{\bf0})$.
""")
    first=repl(first,'$Q$ over $J(U)$.',r'$Q=\mathcal Q_*$ over $J(U)$.')
    first=repl(first,r'$A_Y=A_U=:A$',r'$A_Y=A_U=:A_{\rm low}$').replace('in $A$ by $b$','in $A_{\\rm low}$ by $b$')
    first+=r"""
In what follows the lifted parameters include the Haar coordinate.
Fix almost every $b$. Write $u$ also for a point on the lifted
base $\widetilde U_b$, and $\nu$ for its measure. Write $\pi_*^c$
for the lifted parameter measure over a typical $c$, and $\pi_*$
for its mixture with $\rho=\rho_b$. Each of these measures is
$\sigma$-finite, disintegrating into probabilities over $u$ in
any single slot, since this marginal is always $\nu$. The lines
in the state fibres and their matchings are those of
Theorem~\ref{thm:representation}, pulled back to these spaces.
"""
    transfer=a[a.index('In the square of'):a.index('The rest of')]
    transfer=transfer.replace('[K], Section 7',r'Section~\ref{sec:joining}')
    transfer=repl(transfer,'the spectral projections restrict to component projections.',r'''the spectral projections restrict to component projections.
Indeed the scalar spectral measures disintegrate by their
countably many Fourier coefficients, also for the projections
of a countable dense algebra and the differences from them.
Their respective spectral support conditions pass to almost
every component. The restricted low factor is therefore exactly
the low factor there. Its $H$ action agrees almost everywhere
in the Haar variable by uniqueness of extension from $D$.''')
    transfer=between(transfer,'This is the\ntwo-slot argument','In a column,',r'''More explicitly,
\eqref{eq:sated} for $\mathcal O_{\{1,2\}}$ says that the kernel
for the row given the first two columns and the outer slope
is its old kernel given the shared cells and this slope.
The common $c$ is already determined by one column, the slope
and $h$. Thus applying this kernel leaves the two column
posteriors independent. ''')
    transfer=repl(transfer,'Integrate only the displayed product kernels, as in [K], so no',r'Integrate only the indicated product kernels, so no')
    t=lines(1351,1509)
    t=between(t,r'In the weighted joining',r'\begin{enumerate}',r"""For almost every $b$ the following hold on the lifted joining.
""")
    t=between(t,'Use the square',r'Take a measurable choice',r'@TRANSFER@')
    t=between(t,'It takes only countably',r'The three indicator functions of each',r"""It takes only countably many values up to null sets. Indeed, in
any two measurable enumerations, equality of two listed values
off their countable atom sets has product measure zero, using
probabilities equivalent to $\nu$ and viewing the values in the
separable space $L^1(\rho)^3$. Apply absolute continuity of pairs
$1,2$ and $1,3$ to the countably many such tests. Every weighted
line has positive conditional probability of a match and hence
has a value in the resulting countable union of atom sets.

""")
    t=repl(t,'to its first $n$ labels and increasing $n$.',r'to its first $n$ labels over a finite-measure exhaustion of the base.')
    t=repl(t,r'Restrict to this event, of probability $\rho(A)$, normalize,'+'\n'+r'and lift',r'''Restrict to this event, multiply the measure by $1/\rho(A)$
so that the base marginal in each slot stays $\nu$, and lift''')
    t=t.replace('conditioned on its component\nin $A$','restricted to components\nin $A$ and divided by $\\rho(A)$')
    t=t.replace('thm:types','lem:sstypes')
    t=re.sub(r'(?<![A-Za-z\\])d(?![A-Za-z])','c',t)
    t=t.replace(r'\,c\rho',r'\,d\rho')
    t=t.replace('given\n$p$ agree','given\n$p,c$ agree')
    t=t.replace(r'@TRANSFER@',transfer)
    return first+t
if __name__=="__main__" and 'types' in sys.argv:
    write('build/types',common("The weighted inverse theorem")+combined()+components()+arithmetic()+vst())


def geometry():
    g=rr('geometry')
    p=between(g[:g.index(r'\begin{proposition}')],r'We give the',r'\begin{lemma}','\n\n')
    s=lines(3620,3648)
    s=repl(s,r'Consider an ergodic extension $Y|U$ of Theorem~\ref{thm:types}.',r"""In this section abbreviate the lifted extension at our fixed
$b$ by $Y|U$, so that $U=V$ of the preceding lemma.""")
    s=s.replace(' H\\xrightarrow',' G_M\\xrightarrow').replace('$H$','$G_M$').replace('\\in H$','\\in G_M$')
    s=s.replace(r'\theta',r'\tau').replace('h(q','g(q').replace('h(t','g(t')
    s=s.replace('K=\\ker','K_M=\\ker')
    t=lines(3817,3837)
    t+=r"""Fix a type $A$ and write $Z=Z_0$ for the group of
Lemma~\ref{lem:ssKron}, with translations $\delta(q)$ and Haar
measure $dz$. Write $z(u)$ for the corresponding point of $Z$.
"""
    t+=g[g.index('The unrestricted pair law'):g.index('This is exactly the conditional')]
    t+=r""" Denote the difference by $\Delta(d)$, using $d$ for the
component of the lifted joining, previously called $c$. Its
distribution is absolutely continuous with respect to Haar.
"""
    t+=lines(3866,3996)
    t=repl(t,r'bounded by $1/\rho(A)$. Indeed before'+'\n'+r'conditioning on $d\in A$ the second base point has law $\nu$',
        r'''bounded by $C/\rho(A)$. Indeed before
conditioning on $d\in A$ the second base point has a density
bounded by $C$ with respect to $\nu$''')
    t=t.replace(r'\rho(A)^{-1/2}',r'(C/\rho(A))^{1/2}').replace('b(d)',r'\Delta(d)')
    t+=r"""\item On any prescribed compact subset of $Z$, the map
$\beta|_{G'}$ has a Borel section with image in a compact
subset of $G'$. Some compact subset has image of positive
measure. Its differences and finitely many translates then
cover the prescribed compact set. Select there using successive
choices of nested compact sets of decreasing diameters meeting
the desired fibre. The tests are Borel since images of compact
sets are closed.
\end{itemize}
"""
    t+=g[g.index('One must also'):g.index('This gives the uniform bound')].replace('Z_0','Z')
    t+=r""" We use such a section below, also with $G'=G$.

"""
    t+=lines(4006,4109)
    t+=r"""The discrepancy between \eqref{eq:sectionlift} and this last
element lies in a fixed compact subset of $L_0$. Indeed $S_q$
is central and the remaining product is
$s(t)^{-1}s(t+\delta(q))s(\delta(q))^{-1}$ with $t=z-z_0$,
a product with cancelling lattice terms except for one of the
finitely many carries above. Since $L_0$ is closed in $G'$,
its image in $L$ for this compact set is finite. This gives
\eqref{eq:quasilift} and completes the proof of
Theorem~\ref{thm:connectedgroups}.
"""
    t=t.replace(r'\alpha(',r'\delta(').replace(r'H=D\times',r'G_M=D\times')
    t=t.replace('thm:types','lem:sstypes')
    return p+s+t

def applied():
    a=rr('arithmetic')
    x=a[:a.index('The arithmetic input')]+a[a.index(r'\paragraph{Testing'):a.index(r'\begin{lemma}')]
    x+=r"""
A positive successive upper probability in this argument is a
positive $\mathbb P_*$ for some choice of the successive ultralimits.
At each stage one may choose an ultrafilter realizing the scalar
upper limit, with all the outer indices fixed. Our arithmetic
conclusions apply to every such choice. No joining depending on
those new choices is used in \eqref{eq:ssupper}.

"""
    x+=a[a.index('Fix one labelled'):a.index('Call $v\\in M$ admissible')]
    x=repl(x,r'\gamma(s/t)K_M',r'\gamma(r)K_M')
    x=repl(x,'[K], Lemma 4.1',r'Lemma~\ref{lem:stationary}')
    x=repl(x,'in [K], Section 15',r'\eqref{eq:quasilift}')
    x=repl(x,r'Proposition~\ref{prop:sslabels}',r'Theorem~\ref{thm:connectedgroups}')
    x+=r"""
Thus \eqref{eq:acnoorbit} holds. In particular if, for a tuple
$v_i\in M$, the equation
\[
 g(d_1,\widetilde u)v_1+g(d_2,\widetilde u)v_2+v_3=0
\]
holds at some typical base point for a set of samples of positive
successive upper probability, all $v_i$ are admissible. Indeed
the fixed normalizations $\alpha,\beta$ change the quotient
conditions of \eqref{eq:ackernel} by only finitely many factors,
by finite defect. Apply Theorem~\ref{thm:ackernel}.

"""
    return x

def lists():
    a=rr("lists")
    a=a.replace(r'Proposition~\ref{prop:sslabels}',r'Theorem~\ref{thm:connectedgroups}')
    a=a.replace(r'in'+'\n'+r'[K], Section 7,',r'\eqref{eq:inverse}')
    a=a.replace(r'Proposition~\ref{prop:ssadmissible}',r'Theorem~\ref{thm:ackernel}')
    return a

def middle():
    return combined()+components()+geometry()+arithmetic()+vst()+applied()+lists()
if __name__=="__main__" and 'middle' in sys.argv:
    write('build/middle',common("The weighted inverse theorem and local lists")+middle())


def structural():
    return middle()+rr('homogeneous')+rr('record')+ac('inverse')+ac('potential')+''.join(rr(n) for n in ('sections','rows','compare','local','lifting','derivative'))
if __name__=="__main__" and 'structure' in sys.argv:
    write('build/structure',common("Multiplicative recurrence and affine phases")+structural())


def full():
    s=common("Multiplicative density regularity for square coefficients")+ac('intro')+structural()+rr("escape")+rr("fixed")+rr("positive")+ac("close")
    s=s.replace(r'Lemma~\ref{lem:acprimary}',r'Corollary~\ref{lem:acprimary}').replace(r'Lemma~\ref{lem:sstypes}',r'Theorem~\ref{lem:sstypes}')
    return polish(s)

def polish(s):
    s=repl(s,r'At $p>j$ use $a=1$ locally.',r'At $j<p\le B$ use $a=1$ locally.')
    s=repl(s,'Independently at each remaining prime prescribe',r'''Throughout this construction $a,b$ denote residues. Combine them by
the Chinese remainder theorem, using representatives in $[0,Q)$.
Independently at each remaining prime up to $B$ prescribe''')
    s=repl(s,'Every fixed grid and sector has bounded cost in the original triangular\nmeasure, allowing a fixed change of scale. Equivalently one can impose\nthe residue conditions in the original triangle, with the same limits.',r'''Give the allowed residue data the probabilities just described
and use the uniform law on each resulting grid in the original
triangle cut by the sector. In the last block one may take any
one allowed choice at each prime. For each fixed choice the
restriction has bounded cost. The difference from complete
grid boxes of side $\lfloor N/Q\rfloor$ affects only $O_Q(N)$
boundary points.''')
    s=repl(s,r'criterion is monotone in the base.',r'''criterion is monotone in the base. We call $\DD(X\mid{\bf0})$
the \emph{stationary base} and a system equal to its stationary
base \emph{stationary}. In particular this base, as a system
itself, is stationary. Indeed the starting pretentious tests
remain pretentious there. At every later step take conditional
expectations of the approximants \eqref{eq:module} onto the
stationary base. Their coefficients are measurable over the
earlier step, so the same tower is generated within the base.
A finite extension of a stationary system is stationary by the
same criterion, using a measurable finite frame over the base.''')
    s=repl(s,'This map automatically has finite defect by the cocycle rule.',r'''This map has \emph{finite defect}, meaning that
$\gamma(qt)\gamma(q)^{-1}\gamma(t)^{-1}$ ranges in a fixed
finite set, by the cocycle rule.''')
    s=repl(s,r'Denote $\iota(E)$ by $E_0$.',r'''Denote $\iota(E)$ by $E_0$. This Borel subgroup has Haar
measure zero. Otherwise it is open by the positive-measure
difference-set theorem and hence compact. The Borel inverse
to $\iota$ would then be a continuous homomorphism onto the
noncompact group $E$, which is impossible.''')
    s=s.replace('use the following variables:',r'write')
    s=s.replace('Use the following Polish groups and algebraic quotient:',r'Define the Polish groups $\mathcal U,\mathcal Z$ and their algebraic quotient $\mathcal M$ by')
    s=s.replace('everywhere. We need three facts:',r'everywhere. We will use the identities and torsion assertion')
    s=s.replace('into a Polish group admits the continuous correction used here:\nthe set of','into a Polish group admits the continuous correction used here.\nIndeed the set of')
    s=s.replace(r'coefficient at $a\in R$:'+'\n'+'multiplication',r'coefficient at $a\in R$ since'+'\n'+'multiplication')
    s=s.replace('unchanged. Null sets in this pullback remain null almost surely:\naveraging','unchanged. To see that null sets pull back to null sets almost surely,\nobserve that averaging')
    s=s.replace(r'strongly to identity on $\F(U)$ uniformly over the boxes:'+'\n'+'the first',r'strongly to the identity on $\F(U)$ uniformly over the boxes,'+'\n'+'since the first')
    s=between(s,'All estimates pass by bounded spectral integration, first replacing','These conditional expectations preserve',r'''All estimates pass by bounded spectral integration. More explicitly,
condition each leg vector on the low data and its own random block,
averaging the opposite block and the residual lattice sample as
well. Use a fixed fine real sector partition in the low data.
For each character in $\mathscr P$, after removing the common
drift, the scalar value can be approximated by a function of that
leg's data with mean square error tending to zero as the limits
are taken and the real partition is refined. Since conditional
expectation minimizes this error, the spectral theorem gives the
same assertion for the leg vectors. ''')
    s=repl(s,r'law of $\xi(s)$ is uniform on a coset of $F_0$ by the compact law.',r'''law of $\xi(s)$ is uniform on a coset of $F_0$. Indeed use
Lemma~\ref{lem:ssmixed} for the translation action by $\xi$
on $F$ with uniform measure. Its $W$ factor is $F/F_0$, since
the characters of $F$ extending along $\xi$ to $H_j$ are exactly
those trivial on $F_0$. Given the low slopes and the second and
third states, the first is uniform on the prescribed coset,
by \eqref{eq:ssbase}. Divide by the third state and restore the
fixed factors $\xi(\alpha),\xi(\beta)$ to get the claim.''')
    s=repl(s,'graph used in that lemma. The quotient by the kernel is an',r'''graph used in that lemma, by applying \eqref{eq:ssbase} to
the finite translation system as in Lemma~\ref{lem:acuniform}.
The quotient by the kernel is an''')
    return s
if __name__=="__main__" and 'test' in sys.argv:
    write('build/density',full())
if __name__=="__main__" and 'density' in sys.argv:
    write('square-density',full())


