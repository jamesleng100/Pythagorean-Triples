#!/usr/bin/env python3
"""Assemble a self-contained short research draft from the longer manuscript."""
from pathlib import Path
import re

out = Path(__file__).resolve().parent
root = out.parent.parent

def sec(name):
    return (root / 'sections' / f'{name}.tex').read_text().strip()

def local(name):
    return (out / f'{name}.tex').read_text().strip()

def cut(s, start, end=None, new=''):
    i = s.index(start)
    j = s.index(end, i+len(start)) if end else len(s)
    return s[:i]+new+s[j:]

def before(s, marker):
    return s[:s.index(marker)]

def after(s, marker):
    return s[s.index(marker):]

def between(s, start, end):
    return before(after(s, start), end)

def sub(s, *pairs):
    for old,new in pairs:
        if old not in s:
            raise RuntimeError(f'Missing text {old!r} in {s[:80]}')
        s=s.replace(old,new)
    return s

master=before((root/'main.tex').read_text(),r'\input{sections/intro}')
master=cut(master,r'\ifdefined\ThreeOnly',r'\definecolor',r"""\newcommand{\drafttitle}{Partition regularity of Pythagorean triples}
""")
sensor=sec('sensors')
intro=local('opening').replace('% THEOREM',between(sensor,r'\begin{theorem}\label{thm:allcolours}',r'\begin{proof}'))
parts=[master, intro, r"""\clearpage
\tableofcontents
\clearpage""", sec('mixed'), sec('weighted')]

# Fix only the weighted procedure. Position 1 suffices in the last proposition.
t=cut(sec('tower'),r'\subsection{Layouts and limits}',r'\begin{equation}\label{eq:functor}',r"""\subsection{The weighted joining}
Fix successive free ultralimits in the order of Section~\ref{sec:weighted},
using the same procedure on every system. In the innermost average
we can restrict to any prescribed sequence of sizes tending to infinity.
Write $\lim_*\mathbb E$ for the resulting expectation. It defines
a joining $J_*(Y)$ on $Y^3$, with coordinates $y_i$, by
""")
t=cut(t,' We will also use this comparison',r'\subsection{Two relative estimates}','\n\n')
t=before(t,'For position 2 we prove by induction').strip()+'\n'+r'\end{proof}'
t=cut(t,'In fact \\eqref{eq:weighted} holds as soon',r'\end{proposition}','\n')
t=sub(t, (r'\lim_\tau',r'\lim_*'),(r'J_\tau','J_*'),('Q_i','P_i'),('Q_j','P_j'),
      ('every separated pair',r'all $i\ne j$'),('a separated pair','distinct slots'),
      (', also at isolated positions',''),('eq:sepscalar','eq:scalar'),
      ('Every coordinate of the weighted joining','Independence at the first position'))
parts.extend([t,sec('crossing')])

# Sate only among ergodic extensions. Use an inner component at a time.
c=sec('components')
j=cut(sec('joinings'),r'A distinguished triple',r'\begin{theorem}',r"""For an extension $Y|U$ set
\[
 \mathcal Q_*=\mathsf C\big(J_*(Y)\mid J_*(U)\big),\qquad
 \pi_*=\operatorname{Law}(p),\quad p\text{ the }\mathcal Q_*
 \text{ coordinate}.
\]
Thus $p$ records every $u_i$, written $u_i(p)$. Let $\lambda_p$
be the conditional law of the triple given $p$, and $\nu$ the law of $U$.
Write $d$ for the ergodic component of $J_*(Y)$ and $\pi_*^d$ for
the corresponding conditional law of $p$.

""")
j=cut(j,'In particular let $|f_i|',r'\subsection{Sating')
j=sub(j,('[Simultaneous representation]','[Representation]'),
      ('Let $M(X|B)$ and fix a countable list of averaging procedures as above.\nThere exist a system',
       'Let $X$ be ergodic and suppose $M(X|B)$. There exist an ergodic system'),
      ('In each $\\lambda_p$',r'In $\lambda_p$'),
      ('For every distinguished triple $e$, almost surely in $p$,','Almost surely in $p$,'),
      ('at each position $i\\in e$','at each position $i$'),
      (r'\lambda_{p,e}',r'\lambda_p'),
      ('An admissible object consists of a system','An admissible object consists of an ergodic system'),
      ('by the martingale convergence theorem. On each','by the martingale convergence theorem. Ergodicity persists by projecting\ninvariant functions onto the finite stages. On each'))
j=cut(j,r'\subsection{A square made',r'\end{enumerate}',r"""\subsection{A square from an ergodic component}
Let $Z=J_*(Y)$ and $V=\mathcal Q_*$. The tower construction gives
$M(Z|V)$. Write $Z_d$ for a typical ergodic component and $V_d$ for
the restricted base.
""" + between(c,'In detail, $V$ contains','In the square construction')+r"""
Projection onto any state $y_a$ makes $(Z_d,V_d)$ an admissible
extension of $(Y,U)$. If $a\ne b$ this remains so after adjoining
$y_b$ to $V_d$, since the conditional law of $y_a$ is still $\eta_{u_a}$.

Consider $J_*(Z_d)$ as the law of the matrix $(y_{a,j})$ and put
\[
 E=\mathsf C\big(J_*(Z_d)\mid J_*(V_d)\big).
\]
Write $q_j$ for the parameter of column $j$ and $p_a$ for that of
row $a$. Both are functions of $E$, the second by functoriality
for the projection onto $a$. We claim
\begin{enumerate}
""" + between(j,r'\item Given $E$, any two separated columns',r'\item Suppose $a,b$')+r"""\item For $a\ne b$, given $E$, row $b$ and the two full columns
with indices in $J=\{1,2,3\}\setminus\{j\}$, the law of $y_{a,j}$ equals
its conditional law in $\lambda_{p_a}$ given its two row partners.
""" + between(j,r'This is \eqref{eq:sated} for',r'\end{enumerate}'))
j=cut(j,'After restriction to any two distinguished triples','The orientations',r"""These are the hypotheses of Proposition~\ref{prop:cross} at almost every $E$.
""")

j=cut(j,'In particular, given the common $u$',r'\subsection{From crossings',r"""Thus a row and a column parameter have the product of their
conditional laws over the common $u$, with column law $\pi_*^d$.

""")
j=cut(j,'For an occurrence (procedure','Here is the projection',r"""For each position, fix $u$ and let $P$ be the random active
projection under the conditional distribution of $p$ given $u$
at that position. By \eqref{eq:singlecross} and
Proposition~\ref{prop:cross}, for almost every $u$ two independent
draws $P,P'$ from any two positions, possibly the same, commute and
their intersection is spanned by common exact lines. Indeed, the
property is measurable by the preceding paragraph. For almost all
$d$ it holds under the product kernel with column law $\pi_*^d$.
Since $d$ is independent of each $U$-coordinate by ergodicity of
$Y$, integrating those kernels gives precisely the assertion with
column law $\pi_*$. This avoids any measurability requirement on
the outer ultralimits as functions of $d$.

""")
j=sub(j,(r'\lambda_{\sigma,q_j}',r'\lambda_{q_j}'),
        (r'\lambda_{\tau,p_a}',r'\lambda_{p_a}'),
        (r'\pi_\sigma',r'\pi_*^d'),
        (r'J_\tau','J_*'),(r'\mathcal Q_\tau',r'\mathcal Q_*'),
        ('separated','distinct'),('occurrence','position'),
        (r'applied to $M(Z|V)$',r'applied to $M(Z_d|V_d)$'),
        ('with base $V$','with base $V_d$'),('adjoined to $V$','adjoined to $V_d$'))
c=cut(c,'We give more information',r'In the weighted joining',r"""Use the extension of Theorem~\ref{thm:representation}.

\begin{theorem}\label{thm:types}
""")
c=cut(c,r'\emph{Sating with ergodicity.}',r'\noindent\emph{Membership')
c=before(c,'One consequence is a version')
c=sub(c, ('Use the square with both procedures weighted, keeping the inner\ncomponent $d$ fixed as just described.',
          'Use the square of Section~\\ref{sec:joining}, with the inner component $d$ fixed.'))
o=cut(sec('obstruction'),'In the three-colour','Use the weighted')
o=cut(o,'For each ordered choice','there are',r'For $i=2,j=3,s=1$, ')
o=cut(o,'If $s=1$ the probability','Use Bessel',r"""By \eqref{eq:weighted} the probability is
\[
 \mu_B(D_0)\int\mathbb E({\bf1}_A\mid\mathcal F(Y))^2>0 .
\]

""")
o=before(o,"Use Bessel's inequality")+local('product')
o=sub(o,('A finite obstruction to more colours','A finite obstruction to recurrence'))
parts.extend([j,c,o])


# Only D itself is needed in the projective step.
p=cut(sec('projective'),'Permutations of the finite sets','Here we exclude')
p=before(p,'This argument concerns actual linear relations')
p=cut(p,'Fix a finite-index subgroup',r'\begin{lemma}', '\n\n')
p=sub(p,('D\'','D'),('q_1','r_1'),('q_2','r_2'),
      ('zero\non $\\mathcal D$.','zero.'),
      ('conditioned on $\\mathcal D$ and on','conditioned on'),
      (" Use $H'=D/\\ker\\eta$, which contains\n$H$ with finite index.",''),
      (' Restricting\nto the given cosets proves the last assertion.',''),
      ('on a subset of $\\mathcal D$ of','on a set of'),
      ('first on $\\mathcal D$\nand then on','on'))
parts.append(p)

# Elementary arithmetic consequences of the spectral estimates.
de=sec('defects')
dr=sec('derivative')
sl=sec('scalar')
a=r"""\section{Prime values and finite defects}\label{sec:scalar}\label{sec:defects}
""" + between(sl,'For this section',r'\begin{theorem}').replace('For this section say','Say')+r"""
\begin{lemma}\label{lem:fixedatom}
If a homomorphism $\eta:D\to A$ has an atom of positive upper
density for $\eta(n)$ on $[N]$ or for $\eta(r_2)$ on the ordinary
triangle, it has the finite-value property.
\end{lemma}
\begin{proof}
Replace $A$ by the countable group $\eta(D)$. Integrate the squared
modulus of the corresponding scalar average over the compact dual.
By orthogonality this is the collision probability, bounded away from
zero on a subsequence. Aperiodic phases have mean zero, also on the
ratio by \eqref{eq:scalar}. Dominated convergence off the subgroup of
characters with $\xi\circ\eta\in\mathscr P$ shows that this Borel
subgroup has positive measure, so it is open.

""" + between(dr,'The Archimedean exponent',' The image of a compact')+r"""
Thus the Archimedean exponent vanishes by compactness, and the kernel
of the Dirichlet character map is open of finite index in $\widehat A$.
Its annihilator $F\le A$ is finite. If the reciprocal sum over
$p$ with $\eta(p)\notin F$ diverged, the weighted averages of
$|1-\xi(\eta(p))|^2$ on these primes with weights $1/p$ would
converge to zero for each $\xi$ in this kernel by \eqref{eq:pret}.
Their Haar integrals there equal two, contradicting dominated
convergence.
\end{proof}

""" + between(de,'Say a map',r'\subsection{Scalar equations')
a=a.replace('finite image.\n\\end{lemma}',r"""finite image. The same single-value conclusion holds with $r_1/r_2$
in place of $r_1$.
\end{lemma}""")
a=a.replace('possible to obtain the assertion.',r"""possible to obtain the assertion. For $r_1/r_2$, the compact
coordinate alone is again Haar on the full image closure, since
the coordinate at $r_1$ is independent of that at $r_2$.""")

m=after(de,r'\subsection{Finite sets depending')
m=cut(m,'Gaussian integration and','Keep this first cutoff',r"""Gaussian integration as for \eqref{eq:escape}, using
\eqref{eq:scalar} in the ordinary triangle, shows that
$\exp(itv)\in\mathscr P$ for a positive-measure subgroup of $t$,
hence for every $t$. The exponent and character maps in the proof
of Lemma~\ref{lem:fixedatom} give exponent $\alpha t$ and trivial
character for all $t$, by continuity. If for some prime $p>r$
we had $v(p)\ne\alpha\log p$, then for all but countably many
$t$ the scalar average of $\exp(itv(r_2))$ would tend to zero
in the inner successive limits. Indeed \eqref{eq:crtscalar}
applies even at this fixed $r$ since the character has modulus
one. The drift is independent of the choices in $q_2$, and
averaging its exponent at $p$ gives cancellation as $K\to\infty$.
Integrating against a Gaussian with successive reverse Fatou
would contradict the stated bounded interval at positive inner
probability. This proves the claim.

""")
m=sub(m,('the two-term argument of Theorem~\\ref{thm:sparse}','Lemma~\\ref{lem:fixedatom}'),
      ('Lemma~\\ref{lem:ordinaryweighted}','Lemma~\\ref{lem:conc}'),
      ('since the character has modulus\none','since the Dirichlet character is trivial'))
parts.extend([a,m])

# Include both scalar field tests, then lift through principal units.
f=between(de,r'\subsection{Scalar equations',r'\subsection{The two additive tests}')
f=sub(f,(r'Theorem~\ref{thm:scalar},',r'Lemma~\ref{lem:fixedatom},'),
      ('By the analytic argument at the end of Theorem~\\ref{thm:scalar}\npositive upper density of solutions requires $\\gamma=0$ or $2$.',r"""Positive upper density thus requires an identity
$A c_1\sin^\gamma(x)+B c_2\cos^\gamma(x)+C=0$ for $0<x<\pi/2$,
by real analyticity and $x=2\arctan(n/m)$. Indeed a nonidentity
has only finitely many zeros on any compact subinterval. If
$\gamma\ne0$, differentiation gives
$A c_1\sin^{\gamma-2}(x)=B c_2\cos^{\gamma-2}(x)$, forcing
$\gamma=2$ and $A c_1=B c_2=-C$."""))
tr=sec('torsionreduction')
f+=r"""

\subsection{Scalar equations in positive characteristic}
We assume the following statement for the characteristic $\ell$ in
use. Its proof occupies the last part of the paper.
""" + between(tr,r'\begin{quote}',r'A two-term equation')+between(tr,r'\begin{lemma}\label{lem:torsionscalar}',r'\subsection{Principal units in')
f=sub(f,('and extend to $k$ as in Lemma~\\ref{lem:place}.','and extend to $k$ by the valuation extension theorem~\\cite{EP}.'),
      (',\nusing the full Haar law for either ratio as in the proof of\nTheorem~\\ref{thm:deflinear}.','.'))
parts.append(f)

# The derivative argument needs no sparsity conclusion. Its uniform
# homomorphism case and fixed finite-defect case have the same proof.
dr=cut(dr,'We give a positive-density',r'\begin{theorem}',r"""Here $V$ is a rational vector space. We need both a fixed map
of finite defect and a homomorphism allowed to change with $N$.
Convergence in this section refers to the uniform triangle.

""")
dr=cut(dr,'Let $a,b,c\\in V$',r'\begin{equation}\label{eq:derivative}',r"""Let $a,b,c\in V$ vary arbitrarily with $N$. Let $u:D\to V$
either be a fixed map of finite defect or be a homomorphism
allowed to vary with $N$. The set of solutions of
""")
dr=cut(dr,'holds on a set of positive upper density',r'\begin{equation}\label{eq:derivativeconclusion}','for which\n')
dr=cut(dr,'fails has density zero.','We include the analytic','fails has density zero.\n\\end{theorem}\n\n')
dr=sub(dr,(r'Let $u=u_N:D\to\mathbb R$ be a homomorphism and',r'Let $u=u_N:D\to\mathbb R$ be as in the theorem and'),
      ('If $u_N=u$ is fixed, then $u$ is sparse.',''))
dr=cut(dr,'Every weak limit of the empirical','There are distinct fixed',r"""Write
\[
 u(n)=u_0(n)-\sum_j a_j\{u_j(n)\}+b(n)
\]
by Lemma~\ref{lem:floor}, with $u_0,u_j$ real homomorphisms and
$b$ finite valued. For varying homomorphisms just take $u_0=u$
with no other terms. Pass to a subsequence with
$a_j/D_N-k_{j,N}$ converging in $[0,1]$ for integers $k_{j,N}$,
and $e(b/D_N)$ converging for each possible error $b$, where
$e(t)=\exp(2\pi it)$. Use the compact coordinates
\[
 \omega_N(n)=\left(e\left((u_0(n)-c_N)/D_N-\sum_j k_{j,N}u_j(n)\right),
                              (e(u_j(n)))_j\right).
\]
Each character is a constant times a multiplicative phase.
Every weak limit of $(n/N,z_N(n),\omega_N(n))$ for $n$ uniform
on $[N]$ is the product of the law of the first and third
coordinates with uniform measure on the box in the second
coordinate.
By \cite[Theorem 6.1]{FH}, the average of each character against
any fixed mean-zero Lipschitz test of $h_N(n)\Lambda$, restricted
to any interval of $n$ and normalized by $1/N$, is $o(1)$.
This applies to $N$-dependent phases. Approximation, total
equidistribution and the Haar-null boundary of the fundamental
box give the assertion.

For given limiting compact coordinates, $w_N$ has only finitely
many possible limit values. Indeed multiply the first coordinate
by one limiting error phase and by $e(-\sum_j t_j x_j)$, where
$t_j$ are the limiting fractional coefficients and $x_j\in[0,1]$
lift the remaining coordinates. This is a closed relation.
On $A_N$, $w_N(n)=e(R(t,z_N(n)))+o(1)$ uniformly. Thus the
limiting law gives positive mass to the closed condition that
$t\in[\delta,1]$ and $e(R(t,z))$ is among the allowed values.
If $R$ depends on $z$, then for almost every $t$ the section
for each fixed compact coordinate has zero Lebesgue measure in
$z$ by the polynomial zero-set bound. The product assertion
rules this out. Thus $R$ depends only on $t$.

""")

dr=cut(dr,'For every such $n$ we have','The right-hand main term',r"""On a subset of $\gg N$ such $n$, the value
$d_N=u(pn)-u(qn)$ is constant, since it differs from $u(p/q)$
by one of boundedly many errors. Thus there
\[
 R(pn/N)-R(qn/N)=d_N/D_N+o(1).
\]
""")
dr=cut(dr,r'\smallskip'+'\n'+r'\noindent\emph{Atoms force sparsity.}',r'\end{proof}')
dr=sub(dr,('This embedding can be chosen independently at each $N$.',
              'For varying homomorphisms this embedding may depend on $N$.'),
         ('Allow $u,a,b,c$ to vary with $N$. ',''),
         ('The hypotenuse becomes',r"""For a fixed map of finite defect, restrict to a subset of
$\gg N^2$ points where the finitely many errors in evaluating
$u$ on the two norm products and on the four products in the
legs are all fixed. Absorb these in the constants.
The hypotenuse becomes"""),
         (r'$u(d L L'+"')=u(d)+u(|L|)+u(|L'|)$.",r"$u(d L L')=u(d)+u(|L|)+u(|L'|)$ up to the fixed errors."),
         ('sparsity when $u$ is fixed. In the general case, after passing\nto a subsequence, it gives',
          'the existence, after passing to a subsequence, of'),
         ('These are constants on this set. Writing',r"""For a map of finite defect subtract from both constants also the
fixed error in evaluating $u(|\gamma|^2 |z|^2)$. These are constants
on this set. Writing"""))
parts.append(dr)


lv=sec('levels')
atomic=r"""\subsection{A rare-value estimate on linear forms}
Fix $d\ge3$ pairwise nonproportional integral linear forms $L_i$ in
two variables and a bounded polygon of positive area on which they
are positive and bounded by $C$. Take the uniform distribution on
the lattice points of its $N$th dilate. Boundaries are immaterial.

\begin{lemma}\label{lem:atomic}
Let $u_i:D\to A_i$ be homomorphisms to discrete abelian groups and
let $E$ be a coset of a subgroup of $\prod_i A_i$. Suppose that in
$E$ the $i$th entry is determined by the others for a designated
$i$. Put $w(x)=\mathbb P_{n\in[\lfloor CN\rfloor]}(u_i(n)=x)$.
Uniformly over the groups, maps and cosets,
\[
 \lim_{\epsilon\downarrow0}\limsup_N
 \mathbb P\{(u_j(L_j))_j\in E,\ w(u_i(L_i))\le\epsilon\}=0 .
\]
\end{lemma}
\begin{proof}
Restrict to the countable subgroups generated by the data and
suppose the coset is nonempty. Expand its indicator by integrating
characters $\xi=(\xi_j)$ over the annihilator of its subgroup.
The projection of this Haar law to $\widehat A_i$ is Haar by the
uniqueness assumption. Indeed the annihilator of the projected
compact group consists of entries which, supported on this one
slot, belong to the subgroup. Each integrand is a scalar phase
times a product of multiplicative phases $\xi_j\circ u_j$ on the
linear forms, with the rare-value indicator on form $i$.

""" + between(lv,'Here are details verifying uniformity.',r'\begin{theorem}[The first differing')
atomic=atomic.replace('between\n$5N$ and $10N$','between\n$BN$ and $2BN$ for a sufficiently large fixed $B$').replace('triangle','polygon')
atomic=sub(atomic,('$s=3$ to the other three phases','$s=d-1$ to the other phases'),
    ('Replacing all three','Replacing all the other phases'),
    ('other three tests','other tests'),('$U^3$','$U^{d-1}$'),('four pairwise','$d$ pairwise'),
    ('other three\nforms','other\nforms'),('w(U(L))','w(u_i(L_i))'),(r'\xi(U(L))',r'\xi_i(u_i(L_i))'),
    (r'\int_{\widehat A}',r'\int'),('at most $2\\epsilon N$ preimages\nin $[2N]$, each with at most $N$ preimages under $L$',
      'at most $C\\epsilon N$ preimages\nin $[\\lfloor CN\\rfloor]$, each with $O(N)$ preimages under $L_i$'))
atomic=atomic.replace('residues with $[M]$.','residues with $[M]$ for the forms and using centered representatives for the input variables.')
lv=before(lv,r'\begin{lemma}')+atomic+r"""In particular for the four leg factors $m,n,m+n,m-n$, apply
the lemma to the affine equation specifying $U(P_1/P_2)$ for any
homomorphism $U$. Here $C=2$, and any one slot can be designated.

""" + after(lv,r'\begin{theorem}[The first differing')
parts.append(lv)


# Principal units in characteristic zero and characteristic ell are
# treated together. Only the latter can have nontrivial local characters.
sp=sec('sparse')
pr=sec('primary')
base=r"""\section{Principal units in both characteristics}
\label{sec:primary}
Let $R$ be a commutative local algebra over $\mathbb Q$ or
$\mathbb F_\ell$, with maximal ideal $\mathfrak m$, and $M$ an
$R$-module. Suppose $\lambda:D\to 1+\mathfrak m$ is a homomorphism.
We first treat the case of genuine homomorphisms.

\begin{theorem}\label{thm:primary}
If
\begin{equation}\label{eq:moduleidentity}
 \lambda(P_1)v_1+\lambda(P_2)v_2+\lambda(P_3)v_3=0
\end{equation}
holds with positive upper triangular density, then for each $i$
the map to the quotient of $D$ by the stabilizer of $v_i$ has
the finite-value property.
\end{theorem}

\subsection{Detecting finite subgroups}
""" + between(pr,r'\begin{lemma}\label{lem:finiteatom}',r'\begin{proof}')+r"""\begin{proof}
Work in the compact dual $G$ of the discrete group generated by
the data. In the first case Fourier inversion of the collision probability
as in Lemma~\ref{lem:fixedatom} shows that the set of $\xi\in G$
with $|\mathbb E_{n\in[N]}\xi(u(n))|\ge\delta/2$ has measure
$\gg_\delta1$. For this set, Hal\'asz's mean value theorem
\cite[Theorem 2.1]{BGS} gives
""" + between(sp,r'\begin{equation}\label{eq:halaszbound}','The same bounds')+r"""
In each case the difference set of the good characters contains an
open symmetric neighbourhood $O$ of zero of measure bounded below,
by taking points of positive overlap with a translate.
""" + between(pr,'Work in the\nopen subgroup','In the first case we obtain')+r"""
In the second case the given bound holds on $G'$ with a larger
constant by the triangle inequality. In the first we obtain
\eqref{eq:halaszbound} on $G'$ with similarly enlarged bounds.
""" + between(sp,'Choose the $t(\\xi)$','Integration in $\\xi$')+r"""
In either case integration over $G'$ gives the conclusion with
$F=(G')^\perp$, of order $[G:G']$.
\end{proof}

""" + between(sp,r'\subsection{Primes tending',r'Here is the application to modules.')

fp=between(pr,'We need a form of Lemma',r'\subsection{A bound independent')
fp=sub(fp,('into finite abelian groups','into finitely generated abelian groups'),
          ('Lemma~\\ref{lem:halasz}','Lemma~\\ref{lem:finiteatom}'),
          (', as in the proof of Theorem~\\ref{thm:sparse}.','.'),
          ('by the same tail bound as in Theorem~\\ref{thm:sparse}; for',
           'by counting multiples of each large fixed-set prime on the forms,\nusing the summable reciprocal tail and truncating valuations.\nFor'))
base+=fp+r"""\subsection{The equation on eight forms}
""" + between(sp,'Take two rotations', 'At each $N$ pass')+r"""
For each $N$ pass as in Corollary~\ref{cor:local} to the local
subring generated before localization over the prime field by the
$d_i$, the $\lambda(p)$ for $p\le 2N$ and their inverses.
On the submodule generated there by the two leg vectors, the
Krull intersection theorem allows us to preserve all distinct
orbit values of these vectors at $n\le2N$ after quotienting by
a sufficiently high power of the maximal ideal. Use the resulting
ring $R_0$ with nilpotent maximal ideal $I$ and module $M_0$,
dividing the ring by the annihilator of the module if necessary.
Write $I^h=0$ and $U:D\to 1+I$ for the resulting homomorphism on
the primes up to $2N$, extended trivially elsewhere. Its image
is finitely generated abelian. In characteristic $\ell$ it is a
finite $\ell$-group since $g^{\ell^n}=1$ for every $g\in1+I$
as soon as $\ell^n\ge h$. In characteristic zero it is torsion-free,
since $1+g+\cdots+g^{d-1}$ is a unit for $d\ge1$.

We must test \eqref{eq:fourproducts} also on earlier quotients
by powers of $I$. In the resulting module write $H$ for the
faithful image of the units in use on the given list of vectors.
""" + between(pr,'Write $H_i$ for the quotient',r'\subsection{Lifting through nilpotent ideals}')

base=sub(base,('depending only on $\\delta,\\ell,a$ and','depending only on $\\delta$, the characteristic and'),
           ('We first bound the order',r"""In characteristic zero $F_N$, and hence every $\theta_p$, is
trivial by torsion-freeness. We can proceed directly to the
valuation terms in this case. In positive characteristic
we first bound the order"""),
           ('with probability\n$1/(2p)$ as in Theorem~\\ref{thm:sparse}.',r"""with probability
$1/(2p)$. Indeed, outside the finitely many primes dividing the
determinants of pairs of forms, the respective probabilities
are $1-O(1/p)$ and $1/p+O(1/p^2)$ by counting residues."""))
base=cut(base,'In characteristic $\\ell$ the second modulus','the unbounded order',r"""In characteristic $\ell$ this second modulus is
$(X-1)^{\ell^b}$. Thus $D(X)=(X-1)^l E(X)$ over $\mathbb F_\ell$
with $l<\ell^b$ and $E(1)\ne0$. The adjugate identity shows that
$D(g)$ kills all $y_j$, hence all $w_i$. Since $E(g)$ is a unit,
$(g-1)^{\ell^b}=g^{\ell^b}-1$ kills all these vectors. This contradicts
""")
base=cut(base,'Use increasing finite selections','This shows that',r"""Use increasing finite selections. In characteristic zero every
finite subgroup is trivial. In positive characteristic $H_i$ is
finite, so we can pass to a subsequence to get the same subgroup
for every selection.

""")
lift=r"""\subsection{Lifting through nilpotent ideals}
\begin{proof}[Proof of Theorem~\ref{thm:primary}]
A single solution expresses $v_3$ in terms of the other two,
so its orbit map factors through their joint orbit map and it
suffices to control the legs. Use the reduction to
\eqref{eq:primaryfour} with $g_i=U(L_i)$ and $c_i=d_i$ described
above, with probability at least $\delta>0$ on our fixed polygon.
""" + after(pr,'For a level $k$ reduce')
lift=cut(lift,'Its slot homomorphism on the subgroup','Taking the first level',r"""More precisely, the previous prefixes
specify a product of cosets in $\prod_i H_i$. Within this product
the new equation is affine additive in the increments. Thus the
constraint gives a coset of a subgroup, and each slot is determined
by the others by invertibility of the coefficients. Apply
Lemma~\ref{lem:atomic} to the eight forms, retaining trivial slots
as dummy forms. If the largest atom in one slot tended to zero,
the event would have probability tending to zero, a contradiction.

""")

lift=cut(lift,'Restoring the finitely',r'\end{proof}',r"""The quotient
preserved all distinctions on this interval, so the original
orbit maps have atoms of mass bounded below on arbitrarily
large intervals. Lemma~\ref{lem:fixedatom} gives the assertion.
""")
lift=sub(lift,('depending only on $\\delta,\\ell,a$ and','depending only on $\\delta$, the characteristic and'))
parts.extend([base,lift])


# Two additive tests and the principal-unit induction.
fl=sec('deflift')
b=r"""\section{Lifting the finite-defect equations}\label{sec:deflift}

""" + between(de,r'\subsection{The two additive', 'We give the modifications')+r"""For \eqref{eq:defder} replace $u(r_i)$ by $u(P_i)-u(P_3)$
plus one of finitely many errors. For each choice of the two errors,
multiplication by $P_3^2$ gives \eqref{eq:derivative} with the
corresponding constants. Theorem~\ref{thm:derivative} therefore
gives $u(r_1)+a=u(r_2)+b=c$ outside a set of triangular density
zero on the solutions. Apply Lemma~\ref{lem:defatom}.
\end{proof}

\subsection{Principal units}
Let $R$ be a commutative local algebra over $k=\mathbb Q$ or
$k=\mathbb F_\ell$ with maximal ideal $\mathfrak m$. We return
to the weighted probability.

\begin{lemma}\label{lem:ordinaryweighted}
If $g:D\to1+\mathfrak m$ is a homomorphism and
\[
 g(r_1)w_1+g(r_2)w_2=w_3
\]
in an $R$-module on a set of positive weighted frequency,
then $g(D)w_1$ is finite.
\end{lemma}
\begin{proof}
""" + between(tr,'By Theorem~\\ref{thm:primary}', 'This proves the homogeneous case.')+r"""
In characteristic zero this finite orbit is a singleton, since for
$x\in1+\mathfrak m$ the sum $1+x+\cdots+x^{n-1}$ is a unit for
all $n\ge1$. In particular $x^n$ fixing a vector forces $x$ to fix it.
\end{proof}

""" + between(fl,'We will need an elementary',r'\subsection{The global conclusion}')
b=sub(b,('A=\\mathbb Q[\\Lambda]','A=k[\\Lambda]'),
      ('$\\mathbb Q[\\Lambda_i]$ has rational','$k[\\Lambda_i]$ has $k$-linear'),
      ('\\subsection{Two principal-unit tests}\n','For characteristic zero we also need a test with square coefficients.\n'),
      ('Let $g:D\\to1+\\mathfrak m$ have finite defect.','Suppose $k=\\mathbb Q$ and let $g:D\\to1+\\mathfrak m$ have finite defect.'))

tb=between(tr,r'\subsection{Principal units in',r'\subsection{Commuting actions}')
tb=cut(tb,'First suppose $g$','we induct','As in the preceding proposition ')
tb=cut(tb,'The construction before','In this larger module',r"""This is the construction before Proposition~\ref{prop:defprincipal},
applied to $C/C_n$ with $k=\mathbb F_\ell$.

""")
tb=cut(tb,'For each value $s$',r'\end{proof}',r"""Conclude by the same rank descent as in
Proposition~\ref{prop:defprincipal}. Explicitly, each
$s\in L(g(D))$ is a rational multiple of the nonzero value on
some $b\in B$. Choose the corresponding rational power $b_s$ by
the same faithfully flat extension, valid also for inseparable
roots. On the enlarged group extend $L$ by taking a common
positive power landing in $\Gamma$ and dividing its $L$-value by
that exponent. The corrected map $g(q)/b_{L(g(q))}$ has defects
in the kernel of $L$ inside $\langle B,b_s\rangle$, whose rank
is strictly smaller than that of $B$. Fix the two corrections on
a positive weighted subset of solutions and apply induction,
restoring the finite factors and using injectivity under the
extension of scalars.
""")
parts.extend([b,tb])

# One localization proof over either prime field.
g=between(fl,r'\subsection{The global conclusion}',r'\begin{proof}')
g=sub(g,('on a rational vector\nspace $V$',r'on a vector space $V$ over $k=\mathbb Q$ or $k=\mathbb F_\ell$'),
    ('For $j=0,2$ put','In positive characteristic assume $(\\mathrm S_\\ell)$. For $j=0$ or, in characteristic zero, $j=2$, put'),
    ('These are $\\Lambda$-submodules and their intersection is zero.',
     r"""Put $W_2=0$ in positive characteristic. These are $\Lambda$-submodules
and their intersection is zero."""),
    ('all three vectors belong to $W_2$. In that case','all three vectors belong to $W_2$. In characteristic zero in this case'))

g+=r"""\begin{proof}
Use the subgroup generated by $g(D)$ and the module generated by
the tuple over its $k$-group algebra. Localization at all maximal
ideals jointly separates elements, since the annihilator of a
nonzero element lies in a maximal ideal. In one localization,
write $R$ for the local ring, $\mathfrak m$ for its maximal ideal,
$\kappa$ for its residue field, $G(q)=[g(q)]$ and $f(q)$ for
the residue of $G(q)$. If $f(D)$ is finite, correct $G(q)$ by
one of finitely many units to a principal-unit map of finite defect.
Fix the two corrections at $r_i$ on a subset of positive weighted
frequency. Proposition~\ref{prop:defprincipal}, part 1, or
Lemma~\ref{lem:torsionprincipal} gives a finite orbit of the
localized $v_1$.

Suppose $f(D)$ is infinite and the localized module is nonzero.
If $v_1$ has nonzero reduction modulo $\mathfrak m$ times the
module, apply a functional nonzero on it. An equation with just two
terms is impossible by Lemma~\ref{lem:defatom} for $r_1$ or
$r_1/r_2$, using finite defect for the latter. One term alone
is impossible. Thus we have three nonzero coefficients. In
positive characteristic this contradicts Lemma~\ref{lem:torsionscalar}.
In characteristic zero,
""" + between(fl,'By Theorem~\\ref{thm:defscalar}','If $f$ has finite image,')+r"""
Suppose instead that $v_1$ reduces to zero. The other two vectors
then have nonzero proportional reductions by Nakayama and one
instance of the equation. Thus $v_2$ generates the localized module.
""" + between(tr,'We show $v_1$ vanishes','In every localization the first orbit')+after(fl,r'\smallskip'+'\n'+r'\noindent\emph{Simultaneous projections.}')
g=cut(g,'using Nakayama. Embed','embedding. The homomorphism',r"""using Nakayama. Embed the additive group of $\kappa$ into a
divisible group $A$, using $\kappa$ itself in characteristic zero.
In characteristic $\ell$ map an $\mathbb F_\ell$-basis to order
$\ell$ elements in separate copies of $\mathbb Q/\mathbb Z$.
Write $\iota$ for this """)
g=sub(g,('zero,\nBy Theorem','zero,\nby Theorem'),
      ('identify $k$ with','identify $\\kappa$ with'),
      ('In each localization of the normalized class',r"""In positive characteristic this proves $v_1\in W_0$. Under the
no-atom hypothesis it then vanishes, and so do $v_2,v_3$ by
\eqref{eq:defvector}. We continue in characteristic zero.

In each localization of the normalized class"""),
     ('by the finite-slope calculation of\nLemma~\\ref{lem:truesquare}.',r"""by the following finite-slope calculation. For fixed normalized
values $a,b,c$, the equation is $r_1^2(a-b)+b+c=0$. Unless
$a=b=-c$ this allows at most one slope, which has density zero."""))
parts.append(g)


# The compact-kernel and conditioning proofs work in either characteristic.
tt=sec('transport')
t=before(tt,'Here we generalize')+r"""Consider an ergodic extension $Y|U$ of Theorem~\ref{thm:types}.
A \emph{group of phase lines with transport} consists first of
a countable abelian group $M$ and measurable phases $F_v$ on $Y$
for $v\in M$. On almost every fibre their lines are orthogonal
and multiply according to $M$, with $F_0=1$. We require continuous
surjections
""" + between(tt,r'\['+'\n'+r' H\xrightarrow',r' and a measurable cocycle')+r"""
and a measurable cocycle $h(q,u)\in H$ such that the phase
$T_q F_v$ on the fibre at $u$ represents the line $h(q,u)v$ and
\begin{equation}\label{eq:cocyclelift}
 h(qt,u)=h(q,u)h(t,T_q u).
\end{equation}
We require
""" + between(tt,r'\begin{equation}\label{eq:quasilift}',r'\begin{theorem}')+r"""
\begin{theorem}\label{thm:quasirec}
Use $X,B,Y,U$ as in Section~\ref{sec:obstruction}. Suppose each
type can be covered by countably many measurable families of lines
such that the union of any two families of the same type lies on
almost every fibre in one group with the above transport data
and with $M$ torsion-free. Then every finite measurable colouring
of $X$ has positive monochromatic probability in its weighted joining.
\end{theorem}

We treat two cases together. In characteristic zero take $M$
torsion-free and let $V=M\otimes\mathbb Q$. In positive characteristic
assume $(\mathrm S_\ell)$ and take $M$ killed by $\ell$, so
$V=M$ is a vector space over $\mathbb F_\ell$. In either case
$H$ acts on $V$. In characteristic zero put $R(h)=(\theta\sigma h)^{-2}h$.
As before $r=P_1/P_2$ when used in the ordinary triangle estimate,
and $r_i=P_i/P_3$.
""" + after(tt,'As $K$ is normal')
t=sub(t,('After\nclearing denominators','After\nclearing denominators when necessary,'),
    ('Clear denominators in $v$.','Clear any denominators in $v$.'),
    ('Put\n\\[\n \\Sigma=',r"""In positive characteristic let $\Sigma=0$. In characteristic zero put
\[
 \Sigma="""),
    ('Outside a set of triangular density zero all','In characteristic zero, outside a set of triangular density zero all'))

t=cut(t,'We give the changes to Lemma','Write $K_i$',r"""The all-zero tuple is immediate. One surviving term is impossible,
and two are negligible by \eqref{eq:noquasiatom} and finite defect
on ratios. Assume all terms are nonzero.

""" + between(tr,'Outside an exceptional set of triangular','The normal cores'))
t=cut(t,'Pass as in Lemma','Its image $\\Lambda_c$','Pass to the centralizer of this finite kernel. ')
t=t.replace('Let $e$ be its exponent.',r"""In positive characteristic proceed as follows.
""" + between(tr,'Let $P$ be the $\\ell$-primary','For completeness write') .replace('$M[\\ell]$', '$V$')+r"""In characteristic zero put $P=\{1\}$.

Let $e$ be the exponent of $K_c$.""")
t=cut(t,'Decompose over', 'A final finite change',r"""Extend scalars to an algebraic closure and decompose by the
characters of $K_c/P$, of order invertible in the field. For
each character with a surviving tuple, lift $f$ projectively
on this space and apply Theorem~\ref{thm:projective}.
The central lifts of $z(q)$ belong to the fixed commutative
coefficient algebra generated by the lifts of $\Lambda_c^e$ and
their inverses. The conclusion concerns the same scalar
commutators on the original character space. Intersecting over
the surviving characters gives a finite-index subgroup $D''$
such that the lifts of $f(D'')\Lambda_c^e$ commute on the module
generated by the tuple under the centralizer. Indeed the
centralizer preserves each character space.

""")
t=cut(t,'Theorem~\\ref{thm:deflinear} applies','\\end{proof}',r"""Theorem~\ref{thm:deflinear} applies by \eqref{eq:noquasiatom}.
In positive characteristic it gives a contradiction, since the
tuple is nonzero. In characteristic zero the three vectors have
finite normalized orbits for these operators. Reversing all changes
gives $v_i\in\Sigma$, since the discarded kernel acts trivially
on the module being used. Finally in \eqref{eq:quasiequation}
the normalized values range over finite sets. The finite-slope
calculation in Theorem~\ref{thm:deflinear} proves the stated alignment.
""")

t=sub(t,('operators on this rational space','operators on this space'),
    (r'\begin{lemma}\label{lem:reduceframe}',r"""The next two lemmas concern only characteristic zero.
In positive characteristic we keep the original coordinates,
$M(u)=M$, and use \eqref{eq:uniformorbits} directly in place of
the quotient estimate.

\begin{lemma}\label{lem:reduceframe}"""),
    ('Suppose a torsion-free group of lines\nwith the transport data of this section is given, in the new\ncoordinates.',r"""Use a group of lines in either characteristic with
the transport data of this section, in the indicated coordinates."""),
    ('In addition, let $N_0',r'In addition, in characteristic zero let $N_0'),
)
t=cut(t,'Each remaining term requires','In the second case the actual frames',r"""Each remaining term requires an actual equation
\eqref{eq:quasiequation} for a fixed tuple, with $h_a=h(P_a,u)$.
By Lemma~\ref{lem:quasiactual}, up to weighted frequency zero
such an equation forces all labels into $\Sigma$ and in
characteristic zero
\[
 \epsilon_i R(h_i)v_i=\epsilon_j R(h_j)v_j .
\]
""")
t=t.replace('Lemma~\\ref{lem:sigmadispersion} makes the probability',
            'Lemma~\\ref{lem:sigmadispersion} or \\eqref{eq:uniformorbits}\nmakes the probability')
t=t.replace('On a positive-measure subset of its $A$ fix the types and\nfamilies of the first $M$ lines whenever weighted, by countability.',
            'On a positive-measure subset of its $A$ fix the types and\nfamilies of the first $M$ lines, by countability.')
t=t.replace('pairs of distinct weighted\nindices','pairs of distinct\nindices')
parts.extend([t,local('../simpler-blocks')])


torsion=between(tr,r'\begin{theorem}\label{thm:torsionreduction}',r'We use $r_i')+r"""\begin{proof}
For a fixed type and any pair of families from
Theorem~\ref{thm:connectedgroups}, restrict their transport
to $M[\ell]=\{v\in M:\ell v=0\}$. Proposition~\ref{prop:sigmamatch}
in characteristic $\ell$ rules out a match of nonzero order-$\ell$
labels in slots 2 and 3 of this group, regardless of the first
partner. Take the countable union over types, pairs of families and
labels. Every element of order $\ell$ in a typical exact group
would supply such a match, since matching is an isomorphism
preserving type. Thus almost surely these groups have no elements
of order $\ell$. Every nonzero torsion group contains an element
of prime order, so the result for all primes gives
Corollary~\ref{cor:connectedgroups}. For the passage to integer
colourings see the proof of Theorem~\ref{thm:allcolours} below.
\end{proof}"""
torsion=torsion.replace('Every nonzero torsion group contains an element\nof prime order','Any element of finite order greater than one generates a subgroup\ncontaining an element of prime order')
parts.append(torsion)

# The positive characteristic scalar theorem. End with the applications.
sn=before(sensor,r'\begin{theorem}\label{thm:allcolours}')
sn=sn.replace(r'\input{sections/slopes}',sec('slopes'))
end=r"""\section{Conclusion}
\begin{proof}[Proof of Theorem~\ref{thm:allcolours}]
""" + after(sensor,r'Corollary~\ref{cor:scalarpositive} establishes')
end=cut(end,'A colouring of the integers avoiding',r'\end{proof}',r"""

Finally, an avoiding colouring of the integers would yield an
avoiding colouring of $D$. Indeed every finite subset can be
coloured by clearing denominators with a common multiplier, so
compactness gives a simultaneous colouring. These avoiding
colourings form a nonempty closed shift-invariant subspace of
the compact space of all colourings of $D$. The abelian group
$D$ preserves some probability measure there by amenability.
Testing \eqref{eq:allcolours} with the colour at $1$ gives a
contradiction since each $(P_1,P_2,P_3)$ is Pythagorean.
""")
parts.extend([sn,end])

doc='\n\n'.join(x.strip() for x in parts)

# Editorial checks on the assembled draft.
doc=sub(doc,
    ('Every weak limit of $(n/N,z_N(n),\\omega_N(n))$ for $n$ uniform\non $[N]$ is the product of the law of the first and third\ncoordinates with uniform measure on the box in the second\ncoordinate.',
     r"""Let $n$ be uniform on $[N]$. In every weak limit of the triples
\[
 (n/N,z_N(n),\omega_N(n))
\]
the second coordinate is uniform on the box and independent of
the other two."""),
    ('term. Put $w_N(n)=e((u(n)-c_N)/D_N)$.','term. Put $e(t)=\\exp(2\\pi it)$ and $w_N(n)=e((u(n)-c_N)/D_N)$.'),
    (r'and $e(b/D_N)$ converging for each possible error $b$, where'+'\n'+r'$e(t)=\exp(2\pi it)$. Use the compact coordinates',r'and $e(b/D_N)$ converging for each possible error $b$. Use the compact coordinates'),
    ('In a rational vector space this is exactly sparsity.', 'In a rational vector space the only possible $F$ is trivial.'),
    ('continuous surjections, $\\Lambda$ countable discrete abelian,','with $\\Lambda$ countable discrete abelian,'),
    ('Keep a continuous action of $H$','We require a continuous action of $H$'),
    ('discrete group $M$,\nand a measurable','discrete group $M$ and a measurable'),
    ('The module $C$ already has this action because each group-ring',
     r"""We may first quotient $R$ by the annihilator of $C$ if $C\ne0$.
In particular an action given by principal-unit lifts need only
be well defined on the module. The module $C$ already has the
required group algebra action because each group-ring"""),
    ('all the conditional laws over $V$ used in that proof are unchanged',
     'the conditional laws given $V$ are unchanged'),
    ('For\na fixed prime and finitely many bounded valuations,','For a fixed prime and bounded valuations,'),
    ('Write $J_*$ for any of the successive weighted limits.\n',''),
)



doc=sub(doc,
    ('for the following two estimates for all bounded $f,g$ on $Y$ with\n$f_U=0$:',
     'for the assertion that for all bounded $f,g$ on $Y$ with\n$f_U=0$ one has'),
    ('We use the following data fields:', 'We use the data fields'),
    ('that $u$ has finite image:', 'that $u$ has finite image. The two conditions are'),
    ('For each $j\\ne1$\nchoose','For each $j\\ne1$ choose'),
    ('five successive differences','three successive differences'),
    ('Let $d=35$.','Let $d=21$.'),
    ('The right side vanishes. Each term except the first vanishes\nbecause it has five differences preserving its argument of $F$',
     'The right side vanishes since the total order exceeds four.\nEach term except the first vanishes because it has three\ndifferences preserving its argument of $F$'),
)


cited={key.strip() for group in re.findall(r'\\cite(?:\[[^\]]*\])?\{([^}]+)\}',doc) for key in group.split(',')}
bib=sec('references')
refs=re.split(r'(?=\\bibitem\{)',before(bib,r'\end{thebibliography}'))
for block in refs:
    key=re.match(r'\\bibitem\{([^}]+)\}',block)
    if not key or key.group(1) in cited:
        doc+='\n\n'+block.strip()
doc+='\n\n'+r"""\end{thebibliography}
\end{document}
"""
doc=re.sub('\n\n\n+', '\n\n', doc)
doc='\n'.join(line.rstrip() for line in doc.split('\n'))
(out/'finite-colours.tex').write_text(doc)
labels=re.findall(r'\\label\{([^}]+)\}',doc)
refs=re.findall(r'\\(?:eq)?ref\{([^}]+)\}',doc)
bib=set(re.findall(r'\\bibitem\{([^}]+)\}',doc))
print('Missing labels', set(refs)-set(labels))
print('Duplicate labels', {x for x in labels if labels.count(x)>1})
print('Missing citations', cited-bib)
print('Tokens (whitespace)', len(doc.split()), 'lines', len(doc.splitlines()))

