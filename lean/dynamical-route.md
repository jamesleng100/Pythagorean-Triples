# The dynamical representation in Lean

This is a working plan for the simplified finite-colour paper. A proposed implication here can still have proof obligations. See the [last complete audit](restart.md) and [work log](work-log.md) for the verification status.

Write $s=2mn/(m^2+n^2)$ and $t=(m^2-n^2)/(m^2+n^2)$. Throughout, the weight is [the same five-parameter law](Pythagorean/BoxWeights.lean). Write $F$ for the group of [locally continuous characters](Pythagorean/LocalCharacter.lean) of $\mathbb Q_{>0}$. A neighbourhood of 1 restricts the real size and the unit class modulo a fixed integer.

## Two scalar estimates

For a draw $x$ keep its angle and the prime data through $R$. Write $x*y$ for the sample obtained by replacing everything else, including the grid position, by the corresponding variables in an independent draw $y$. The map $(x,y)\mapsto (x*y,y*x)$ is a permutation. The two estimates to prove under [cyclic structure](Pythagorean/CubeStructure.lean) are

$$
\mathbb E_x \left|\mathbb E_y \chi(s_{x*y})\psi(t_{x*y})\right|\to0
\quad(\psi\notin F),\qquad
\mathbb E_x\chi(s_x)\psi(t_x)\to0
\quad(\chi\ne1).
$$

When either character is aperiodic, use [joint fixed-grid cancellation](Pythagorean/JointAperiodic.lean). Gaussian Kátai differencing cancels the common norm in the denominator. The resulting eight forms are pairwise independent. Designating a form in the first numerator requires two comparable cutoffs and an additional congruence test.

For pretentious characters write $\chi=\alpha\delta$, $\psi=\beta\epsilon$ with $\alpha,\beta\in F$ and square-summable prime discrepancies for $\delta,\epsilon$. The [concentration estimate](Pythagorean/TailCriterion.lean) should replace the two ratios by products of a common phase and their small prime contributions. For $2mn$, the new bound at an odd prime square comes from the two axes and the kernel of reduction in both coordinates. The first numerator sees the low prime block, the second sees the middle block and the hypotenuse sees neither. The local factor $\beta(t)$ approaches 1. The quotient $s_x/s_{x*y}$ approaches 1 locally after a common nonunit part is removed. Thus $\alpha(s_x)$ is essentially constant in the inner average. If $\psi\notin F$, [the middle product](Pythagorean/MiddleMean.lean) has mean tending to zero.

For $\chi\ne1$, take a prime $p$ with $\chi(p)\ne1$. When $\psi\in F$ it suffices to average $\chi(s)$. Rotate the angle exponent of $p$ down by one, the low exponent of $p$ up by one, and multiply the units at the other low primes by $p$. The endpoint probabilities are $1/(l+1)$ and $1/R$. Away from them the low contribution is multiplied by $\delta(p)$ and the ratio changes by $p$ up to a locally small error. Averaging over the permutation forces the limit to be zero.

## From scalar tests to rotations

Lift the two embeddings into the product of two rational groups through a surjection from a single rational group. Apply [the spectral representation](Pythagorean/VectorSpectrum.lean) of the resulting action to the difference of two averages related by a first-coordinate translation. Its symbol tends to zero by the second scalar estimate. [Dominated convergence](Pythagorean/ReverseFatou.lean) applies at the successive limits, before restriction to the ultrafilter. For compact rotations, smooth a continuous test by a small Haar neighbourhood of the identity. This should yield [the rotation test](Pythagorean/Rotation.lean) and hence the finite-orbit kernel without using the dynamical representation.

## Proposed route for first-coordinate independence

The second-ratio scalar multiplier tends to $1_F$. Work with this projection on every action, including products and twists. For each character $\gamma$, rotate a pair of real Hilbert vectors by $\gamma(q)$ while applying $T_q$ to each coordinate. This is a real orthogonal representation. The second-ratio averaging operators in this representation converge strongly to a projection. On its range, the mean square change from $s_x$ to $s_{x*y}$ should tend to zero. Indeed spectral mass there is carried by $F$, and the local shift estimate applies pointwise to those characters.

For the second slot, subtract its full second-ratio average. The conditional average then has symbol

$$
\mathbb E_y\gamma(s_{x*y})\big(\psi(t_{x*y})-\mathbb E_z\psi(t_z)\big).
$$

Its mean absolute value tends to zero for every $\psi$. For local $\psi$ both terms in parentheses approach 1. For nonlocal $\psi$ use the first scalar estimate. This is designed to show that first-slot tests in the twisted projection have zero centred correlations against rectangles in the other two slots.

A possible shorter proof of the least-factor step uses just one conditional expectation per event $A$. On the joining, project the centred indicator from position 1 onto the opposite pair, calling the result $g_A$. Its pairing against the original centred indicator is $\|g_A\|_2^2$. If all twisted second-ratio projections of $(g_A,0)$ vanish, integration against the spectral measure of $g_A$ controls the mean square of its two-translate correlations. The [selector estimate](Pythagorean/SelectorEstimate.lean) can then force the pairing to be zero for relatively approximable events. This would avoid a general approximation theorem for arbitrary opposite-pair tests.

The proposed least factor uses second-ratio averages with the five-parameter weights. The [original Lean interface](Pythagorean/LabelExtension.lean) instead uses ordinary averages for some of its hypotheses. Passing to the weighted version requires checking the relative square, preservation of conditional laws under enlargement, the extension and the label escape arguments. The crossing, transport and construction of a countable family of modes remain substantial tasks.

