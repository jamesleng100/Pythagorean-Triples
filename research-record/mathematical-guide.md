# A mathematical guide to the working files

Section numbers refer to the [short paper](../finite-colours.pdf) unless the [full paper](../pythagorean-triples.pdf) is specified. The [literature review](../sections/literature.tex) and [bibliography](../sections/references.tex) give the primary references. These are proposed arguments subject to independent review.

## How far do the pair estimates go?

Write $P=(2mn,m^2-n^2,m^2+n^2)$ with $0<n<m$. Averaging over the common multiplier $k$ gives a multiplicative action. A pair intersection for a set $A$ is a Fourier integral of $\chi(P_i/P_j)$ against the positive spectral measure of $1_A$. A triple intersection involves two moving functions multiplied at the same point. Ordinary spectral theory gives no analogous positive measure controlling that product.

For two colours represented by signs, the monochromatic indicator is exactly

$$\frac{1+ab+ac+bc}{4}.$$

Leng's common parameter average and Wesley's positive semidefinite certificate both exploit this identity. For $r\ge3$ choose a random colour triple uniformly within each of two types. Give mass $3/r$ to exactly two equal and the remaining mass to all different. A given pair agrees with probability $1/r$ and is uniform on all ordered pairs by symmetry. Every pair has the same law as in the independent model, though the monochromatic probability has changed from $1/r^2$ to zero.

For three colours, avoidance combined with the weighted lower bound of $3/r$ on the expected number of agreeing pairs forces exactly one agreeing pair in the limiting law. The [three-colour draft](../three-colours.pdf) uses this equality and conditional balance to derive rigidity on a compact group. At four colours the bound is only $3/4$. The equality argument stops there.

## Why perfect correlation suggests the square action

The [finitary theorem](../sections/exact.tex) tests both orders of the legs and an arbitrary abelian target. The proposed classification on positive rationals of $F(a)+G(b)=H(c)$ on all triples is

$$F(t)=\alpha+\ell(t^2),\qquad G(t)=\beta+\ell(t^2),\qquad H(t)=\alpha+\beta+\ell(t^2),$$

with $\ell$ additive on the rationals. On a finite interval, the theorem gives a fixed dilate of a shorter interval. A prime $p\equiv3\bmod 4$ can separate a whole component of the triple system below height $p^2/2$. The [three-colour referee report](2026-12-29/exploration/review-three.md) explains a correction involving smooth denominators in a separate box variant.

On the dual of the additive rationals use $(T_qx)(s)=x(q^2s)$. The character $b(x)=\exp(2\pi i x(1))$ has orthogonal translates at distinct times, yet $T_{P_1}b\,T_{P_2}b\,\overline{T_{P_3}b}=1$ identically. Pair cancellation alone misses this triple.

## Where the whole partition matters

Sections 5–7 adapt the operator argument at a crossing of two arrays from the work on Rokhlin's problem. Two conditional descriptions of the same array constrain the forward and adjoint operators. The draft uses those constraints to obtain a shared family of orthogonal phase lines and a rule for matching triples of lines. See the [operator check](2026-12-30/verification/02-conditional-lines.md) and [original crossing section](../sections/crossing.tex).

Section 8 is where the colouring enters. In a small common box for two truncated lists of coefficients, every locally possible colour has positive conditional probability of appearing at both positions 2 and 3 if the only matches are diagonal. A uniform estimate controls the omitted tail even on a box of small probability. Position 1 must take one of the locally possible colours. Under avoidance a match of distinct labels is therefore necessary. The remaining argument has to exclude those matches on a positive part of the box.

For a single positive-measure set, position 1 can be outside it. For example, $x(1)\in(1/3,2/3)$ defines a set of Haar measure $1/3$ with no Pythagorean return, since the open middle third is sum-free modulo one. This also explains why the [separate density theorem](../sections/density.tex) has a threshold.

## Why there is so much arithmetic

The proposed proof has to control how the labels change under rational dilations, even when the choice of representative is ambiguous. Sections 9–16 handle projective actions, errors in a finite set, lifting through local rings, and the transport of the labels. The issue of finite-order labels leads to the positive-characteristic problem in Section 17.

Here $d$ counts the variables in a minimal algebraic dependence of $f(x_1+\cdots+x_d)$ on lists of functions each omitting an input. In the case $d=2$ the two lists are functions of one variable each. The proof for general $d$ minimizes the length of one list, eliminates other lists by shifted evaluations and compares the same generic array under two large prime dilations. The field-degree argument must use bounds independent of those primes. The [earlier field variants](2026-12-29/exploration/sensors-options.md) and [full manuscript](../sections/sensors.tex) show different treatments. The two appearances of the number two in a two-dimensional array and a two-colour problem are unrelated.

## Two inverse problems

The [weighted criterion](../sections/intrinsic.tex) uses finite sets of solenoid points on a relative square. The uniform triangle has different behaviour. There is a [convergence obstruction](../sections/inverse.tex) and a [suspension example](../sections/suspension.tex) where the ordinary limit detects information invisible to those finite sets. The [descent](../sections/descent.tex) and [equation test](../sections/actual.tex) concern the ordinary conditional mean-square problem on the original fibres. The more concrete [homogeneous description](../sections/homogeneous.tex) assumes pair mixing. Its generalization to arbitrary moving bases is a separate question.

## Three squares

The [progression paper](../squares.pdf) studies nonconstant solutions to $x^2+y^2=2z^2$. Here the diagonal is compatible with every additive phase. The middle-third example gives no obstruction. In a rational parametrization the three forms include two norm forms from the same real quadratic field and a sum of two squares. Cancellation estimates involving linear factors and only one irreducible quadratic do not apply directly.

The [finite density argument](../squares/fifths.tex) and [weighted sign computation](../squares/signfreq.tex) have different hypotheses. The improved threshold for sets invariant under multiplication by squares comes from the latter. The [Ramsey note](2026-12-29/exploration/squares-ramsey.tex) examines obstructions to some simpler constructions. The general assertion for every positive multiplicative density remains unresolved in these notes.

## How to audit the finite-colour argument

The new reports cover [dynamical inputs](2026-12-30/verification/01-dynamical-inputs.md), [conditional lines](2026-12-30/verification/02-conditional-lines.md), [arithmetic and lifting](2026-12-30/verification/03-arithmetic-and-lifting.md), [transport](2026-12-30/verification/04-transport-and-geometry.md) and [positive characteristic](2026-12-30/verification/05-positive-characteristic.md). They describe internal checks, including the dependencies on later results. Independent mathematical review remains essential.
