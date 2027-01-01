# The additive estimate in §13

This note records the argument being formalized. The [work log](work-log.md) distinguishes complete checks and drafts. [LineCriterion](Pythagorean/LineCriterion.lean) asks for the vanishing of [closeRows](Pythagorean/PairedError.lean). The two Gaussian rotations and the removal of the common term have already been formalized. The analytic input used here is [cyclic structure](Pythagorean/CubeStructure.lean).

## The three differences

Write $x,y,a,b$ for the four row entries. Each is a sum of the values of $U$ on two distinct forms, plus a constant. Write $s,t$ for the squared slopes of the rotations. The test is
$$
 |s(x-y)-t(a-b)+(y-b)| < 2\epsilon_N \rho,\qquad
 \rho=|x-y|+|a-b|+|y-b|.
$$
In particular the test fails at $\rho=0$. These three differences suffice as coordinates throughout. Small $\rho$ imposes three bounds on sums with signs, each involving four of the eight forms. Each slot occurs with coefficient $1$ or $-1$ in at least one such bound.

## A majorant directly on the positive rationals

Here is a shorter argument for the rare-value step. It does not require the bounded-coordinate decomposition used below. Suppose that $U(qr)-U(q)-U(r)$ belongs to a finite set $B$. A bound
$$
 |U(a)+U(b)-U(c)-U(d)-s|\le R
$$
puts $U(ab/(cd))$ in a union of $|B|^3$ intervals of radius $R$ with centres independent of $R$. In general let $X$ be the finite list of ratios of interest and $S$ a set of centres for intervals containing their images.

Use [GroupBoxes](Pythagorean/GroupBoxes.lean) with generators in $X$. Let $m_n$ be the maximum number of elements of the $n$th box with $U$ in a single interval of radius $R$. Since $m_n$ grows at most polynomially, choose $n$ with $m_n>0$ and $m_{n+1}\le2m_n$. Let $A$ be a maximizing slice centred at $c$. In the next box retain all points whose $U$ lies within $2R$ of $c+d$ for
$$
 d\in E=\{0\}\cup(S+B).
$$
The resulting set $F$ contains $A$ and $qA$ for every $q\in X$. Each enlarged interval is covered by two intervals of radius $R$, so $|F|\le 4|E|m_n$. Consequently
$$
 K(q)=|F\cap q^{-1}F|/|F|
$$
is at least $1/(4(|S||B|+1))$ on $X$. If $K(n/m)>0$, the difference $U(n)-U(m)$ is within $4R$ of a centre in $E-E+B-B$. In fact take $z$ and $(n/m)z$ in $F$ and subtract the two defect identities with first argument $n/m$ and second arguments $z$ and $m$.

The [spectral kernel](Pythagorean/FourierMeasure.lean) for the constant positive definite function one represents $K$ as the real part of a character average. This gives a majorant for all the tested ratios at once. In the second moment on a designated line, only pairs whose values differ by one of the allowed intervals contribute. The family of centres is independent of the radius, as needed for nesting.

## A single scale and the passage to all scales

For the one-scale argument, preserve the four-term additive relations among the finitely many defects. A finite collection of bounded integer vectors spans all real assignments with each such fixed pattern. A bounded primitive of each integral cocycle is obtained by successively halving the error in its equation on squares. The original map is then an additive map plus a linear combination of bounded maps with integral defect. After scaling by $1/R$, move the integer parts of the coefficients to the first coordinate so reduction modulo one is a homomorphism in each coordinate.

The remaining steps are to remove logarithmic drift from the torus coordinates, prove independence of the corrected phases from continuous shape tests, exclude the limiting angular identities, and use the nested rare-value estimates to pass from a single annulus to arbitrary positive scales. The [manuscript](../partition-simple.tex) gives the argument. Neither the decomposition alone nor the rare-value majorant proves the full estimate.

