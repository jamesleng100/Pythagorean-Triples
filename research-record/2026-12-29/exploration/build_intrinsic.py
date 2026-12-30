from pathlib import Path
S = Path('exploration/squares-dynamics.tex').read_text().splitlines()
def sel(low, high):
    return '\n'.join(S[low-1:high])+'\n'

body = r"""\section{An affine realization of the relative-square factor}\label{sec:splitting}

This section is independent of the arithmetic arguments. We realize
$\mathcal Z_\square(X|B)$ inside an affine system on an extension
by finite sets. This will allow the remaining inverse questions
for the weighted averages to be answered on $X$ itself.

Call a system $W$ stationary here if $\mathsf C(W|\mathbf 0)=W$,
where $\mathbf 0$ denotes the trivial factor. Starting at
$\mathcal I$ gives the same tower limit since invariant
functions have \eqref{eq:module} already over $\mathbf 0$.
In particular $B=\mathsf C(X|\mathcal I)$ is stationary
as a system in its own right. Indeed all its intermediate levels
are contained in the corresponding tower on $B$ by induction,
projecting the approximating $F_{N,a}$ in \eqref{eq:module}
onto $B$ at successor steps. Any joining of stationary systems
is stationary by pullback. Uniformly finite extensions preserve
stationarity, by taking indicators of a measurable enumeration
of the fibres for the $F_{N,a}$ and using the fibre permutations.
Increasing joins of stationary factors are stationary by pullback
and closure. On an ergodic stationary system the base law in
the weighted limit is therefore given by
Proposition~\ref{prop:independentB}, since
$\mathsf C(X|\mathcal H)$ contains $\mathsf C(X|\mathcal I)$.

A homogeneous $L$-coordinate is a measurable $S$ with
$S(T_qy)=q^2S(y)$, with $L=\widehat{\mathbb Q}$ as in
Section~\ref{sec:intrinsic}. By the Weyl argument of
Lemma~\ref{lem:atomdilation} its law is a mixture of Haar and
$\delta_0$, with the coefficient at any nonzero frequency equal
to the mass at zero. We call this the homogeneous calculation.
More generally consider an $L$-valued map $Z$ on a system
$Y$ with factor $U$ satisfying
\begin{equation}\label{eq:sqdphase}
     Z(T_q y)=q^2 Z(y)+\alpha(q,u).
\end{equation}
The measurable translation term is an affine cocycle, meaning
$\alpha(qr,u)=q^2\alpha(r,u)+\alpha(q,T_ru)$.

""" + sel(367,574).replace(r'\eqref{eq:sqdM}',r'\eqref{eq:M2}').replace('We now use the full rational group $D$. Let','Let') + r"""
\subsection{Simultaneous realization}

\begin{proposition}\label{prop:sqdchar}
Let $X$ be ergodic, $B$ a stationary factor of $X$ with
$M(X|B)$. On an ergodic extension $X_\infty$ of $X$ that is
an increasing join of finite extensions of $X$, there is a
factor $\mathcal Z$ containing the pullback of
$\mathcal Z_\square(X|B)$. It has a model with product
probability
\[
 B_\infty\times K,\qquad
         (b,x)\longmapsto(T_q b,q^2 x+a(q,b)).
\]
Here $B_\infty$ is an increasing join of finite extensions
of $B$, hence stationary, $K$ has Haar probability and is dual
to a countable rational vector space $V$, and $a$ is a
measurable affine cocycle. Each homogeneous $L$-coordinate
of $X_\infty$ is already measurable in a finite extension
of $X$ in the increasing join.
\end{proposition}
\begin{proof}
Let $X'$ be a second copy of $X$. Consider the generators
\eqref{eq:kernelapply} of $\mathcal Z_\square(X|B)$, using
the letter $\Psi$ for an equivariant set on $X\times_B X'$.
""" + sel(1064,1079).replace('eq:sqdrelkernel','eq:kernelapply').replace('relative product stability','Lemma~\\ref{lem:stab}').replace('The preservation lemma','Lemma~\\ref{lem:preserve}') + r"""
Use Lemma~\ref{lem:sqdsplit} with $B_0=B$.
""" + sel(630,673).replace("Lemma~\\ref{lem:sqdsplit} to them. ","").replace('for the retained list','for this list').replace('the retained index','the index').replace('eq:sqdM','eq:M2') + r"""
This is an affine extension of the required kind.
""" + sel(1088,1100).replace('is stationary over the trivial factor. By preservation applied','By Lemma~\\ref{lem:preserve} applied').replace('eq:sqdrelkernel','eq:kernelapply') + '\n' + sel(934,945) + r"""In particular the conditional law of $S$ given $X$ has
finite support. It is uniform there by ergodicity, since
the mass at the realized value is invariant.
\end{proof}

\subsection{When an affine translation term can be removed}

On any stationary system $W$, a homogeneous $L$-coordinate
vanishes almost surely. Indeed, on a Haar coordinate alone
\eqref{eq:M2} holds over $\mathbf 0$, by testing characters.
A nonconstant frequency can cancel another at at most one $r$
for each $r'$, and the largest probability of a single $r$
tends to zero. Thus by Lemma~\ref{lem:preserve} this coordinate
cannot be a factor of a stationary system. To cover the mixture
case directly, test $f={\bf1}_{S\ne0}e_1(S)$ on $W$. Its
distinct translates are orthogonal by the homogeneous calculation.
The Cauchy--Schwarz estimate in Lemma~\ref{lem:preserve}
therefore puts it perpendicular to $S(W|\mathbf 0)$.
For all higher levels, equivalently restrict to the invariant
event $S\ne0$ if of positive measure. Stationarity persists
under this restriction since the same approximations on
successive levels work with the bounded change of measure.
The restricted law of $S$ is Haar, giving the contradiction
above. In particular every homogeneous coordinate on an
invariant domain is zero, also by extension by zero.

Suppose $Z$ transforms by \eqref{eq:sqdphase} over a stationary
base $U$ and has conditional law $\kappa_u$. On the set where
$\int e_1\,d\kappa_u\ne0$, there is a unique atom
$\phi(u)$, and
\begin{equation}\label{eq:sqdatom}
      \phi(T_qu)=q^2\phi(u)+\alpha(q,u).
\end{equation}
In fact the nonatomic part has zero first coefficient by the
difference argument of Lemma~\ref{lem:atomdilation}, since
the affine terms cancel. If two atoms are present on a set of
positive measure, they both have mass at least some fixed
$c>0$ on a set of positive measure. On this invariant domain,
adjoining a uniform ordered pair of distinct atoms of mass at
least $c$ gives a finite extension, hence a stationary system.
Their difference would be a nonzero homogeneous coordinate,
a contradiction. This also proves measurability and invariance
of the domain in \eqref{eq:sqdatom}, by enumeration of atoms.

""" + sel(795,871) + '\n' + sel(874,916).replace(r'$T_q(u,x)=(T_q u,q^2x+a(q,u))$ on $U\times K$ be as in'+'\n'+r'Theorem~\ref{thm:sqaffine}.',r'$T_q(u,x)=(T_q u,q^2x+a(q,u))$ act on $U\times K$'+'\n'+r'with product probability as in Proposition~\ref{prop:sqdchar}.' ).replace('Consider a limit of triples with','Consider a limit of the joining laws of actual translates with').replace(r'exclusion of finitely many slopes as in \eqref{eq:sqdfib}.',r"""exclusion of finitely many slopes. Indeed for fixed frequencies
$v_i\in V$ a nonzero contribution requires
$\sum_i P_i^2v_i=0$. This polynomial identity in the slope
holds identically only for $(v_1,v_2,v_3)=(v,v,-v)$,
by $P_1^2+P_2^2=P_3^2$ and the nonconstant ratio $P_1/P_2$.
One can also insert any bounded tests of the individual base
points, so the same vanishing holds conditionally over them.""")
Path('sections/splitting.tex').write_text(body)
signed = sel(952,1060).replace(r'\section{Minimal factors for the weighted scalar Pythagorean average}',r'\section{Minimal factors for the weighted scalar average}\label{sec:signed}').replace(r'Here we assume the weighted relative-square inverse theorem of'+'\n'+r'the main proof. We obtain an intrinsic description for the'+'\n'+r'scalar average itself.',r'We now characterize vanishing of the scalar average itself.').replace('the weighted pair law','Theorem~\\ref{thm:weighted}') + r"""
Apply Proposition~\ref{prop:sqdchar} to this $X$ and $B$.
On the resulting affine system the weighted law of the base
$B_\infty$ is given by Proposition~\ref{prop:independentB}.
It is the independent product of the first coordinate with
two independent copies over $\mathcal F(B_\infty)$.
""" + sel(1101,1123).replace('of $X_\\infty$',r'of $X_\infty$').replace('by the preceding finite extension'+'\n'+'argument and ergodicity',r'by Proposition~\ref{prop:sqdchar}')
Path('sections/signed.tex').write_text(signed)
conv=Path('exploration/squares-convergence.tex').read_text()
conv=conv.replace(r'\section{Successive convergence and mean-square factors}',r'\section{Successive convergence and scalar mean-square factors}\label{sec:convergence}').replace('This section uses the relative-square inverse theorem and\nthe scalar inverse theorem of the preceding notes.\nAll limits below use the weights of the manuscript and the','All limits below use the weights of Section~\\ref{sec:weighted} and the').replace('For this purpose the successive ultralimits used throughout\nshould allow','As in Section~\\ref{sec:tower}, successive ultralimits allow').replace('is one,\nwhereas','is one.\nEvery').replace('Every every','Every').replace('finite F{\\o}lner set','finite F\\o lner set')
Path('sections/convergence.tex').write_text(conv)

