# Relative mixing for the weighted system

This note describes the checked relative-square argument for §5 of the simplified manuscript. The argument assumes [cyclic structure](Pythagorean/CubeStructure.lean). See the [work log](work-log.md) for the verification status. Throughout, $s=P_1/P_3$, $t=P_2/P_3$, and the weights are the five successive averages. Denote by $A_i^r$ the mean of the Koopman maps at $r(p)$ with weights $w_i$.

## Why work directly with $t$?

For every real orthogonal action the scalar dichotomy gives a strong limit of $A_i^t$ which is an orthogonal projection. Denote its range by $F$. For $s$ and $s/t$ the corresponding projections are onto the invariant vectors. In particular they are subprojections of the first one. The inverses of all three ratios give the same respective projections. One can take the strong limits before refining the filter.

Form the least invariant factor $U$ closed under finite relative approximation of events along $t$. The selector argument in [the first-coordinate proof](Pythagorean/JointFirst.lean) uses exactly this family. [SquareAnnihilation](Pythagorean/SquareAnnihilation.lean) proves that the relatively independent square over $U$ satisfies

$$
\lim_i A_i^t(f\otimes f)=0
\quad\text{for every bounded real }f\text{ with }\mathbb E(f\mid U)=0 .
$$

This is enough for the other ratios, and pairing with $1_A\otimes1_A$ gives precisely the average of the squared conditional pair correlations. Pairing with a second copy of the average gives the double average in the relative mixing test.

## A slice of the limiting kernel

Write $\lambda$ for the relatively independent square and $R$ for its diagonal action. Fix $|f|\le L$. On this square let $K$ be the strong limit of $A_i^t(f\otimes f)$. Then

$$
\|K\|_2^2=\langle K,f\otimes f\rangle,\qquad
\mathbb E_p\|R_{t(p)}K-K\|_2^2\longrightarrow0 .
$$

For a bounded $b$ define $Q_b$ to be the Hilbert adjoint of $a\mapsto a\otimes b$. The first marginal gives $\|Q_b\|\le\|b\|_\infty$. Set $h=Q_fK$. Equivariance gives $T_qh=Q_{T_q f} R_qK$.

For fixed $j$, put $K_j=A_j^t(f\otimes f)$. The estimate

$$
\|T_q h-Q_{T_q f}K_j\|_2\le L\big(\|R_qK-K\|_2+\|K-K_j\|_2\big)
$$

controls the average error after first choosing $j$ and then taking $q=t(p)$. For that fixed $j$ there is an explicit finite expansion

$$
Q_{T_q f}K_j=\sum_a w_j(a) T_{t(a)}f\,
    \mathbb E(T_{t(a)}f\cdot T_qf\mid U).
$$

It follows from the conditional independence of the square. The coefficients are uniformly bounded by $L^2$. Quantize the finitely many coefficients to a finite net in the interval. The tuple of choices is a $U$-measurable selector, and each possible tuple gives a fixed function on the original space. The number of functions may depend on the desired error and on $j$, uniformly in the averaging index $i$.

To treat an event $\{h>a\}$ choose $\delta>0$ with $\mu(a<h\le a+4\delta)$ small. Use the selected function with threshold $a+2\delta$ as in [SquareThreshold](Pythagorean/SquareThreshold.lean). Outside the translated thin strip, any error forces the absolute approximation error to be at least $\delta$. This proves finite relative approximation without any assumption on the mass at $a$. Closure of $U$ now makes $h$ measurable in $U$. Thus $\|K\|_2^2=\langle h,f\rangle=0$.

## Application to the joining

[SquareStability](Pythagorean/SquareStability.lean) and [LawRatios](Pythagorean/LawRatios.lean) work for any invariant factor closed under the same relative approximation. [LawPreservation](Pythagorean/LawPreservation.lean) and [LawStability](Pythagorean/LawStability.lean) preserve conditional laws under enlargement, including after adjoining one coordinate. Consequently [LawJoining](Pythagorean/LawJoining.lean) identifies the conditional law in every ordered pair of positions given the enlarged base and one entire coordinate. The remaining representation argument is described in [the restart note](restart.md).

