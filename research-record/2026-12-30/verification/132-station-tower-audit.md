# Homogeneous kernels and unmarked states above a stationary tower

Verification worker, 30 December 2026, 09:00 UTC.

I checked the arguments in station-hom.tex and station-states.tex, including their uses of the finite-dimensional module and trivalent tensor results. The hypotheses here include an ergodic $\sigma$-finite space $Y$, full support of the pretentious spectral space $L^2(W)$, and a countable tower from $W$ to $Y$. Each bounded square-integrable successor test has the module approximation with bounded lists and bounded coefficients over the preceding factor. I found one minor point about the cited cell estimate, with the direct justification below. Under these hypotheses the spectral reductions and conditional independence arguments appear sound.

## Cells and mixed terms

The statement of [Frantzikinakis, Klurman and Moreira, Theorem 3.1](https://arxiv.org/pdf/2407.08360#page=12) assumes a homogeneous convex region. For fixed residues partition the triangle by intervals in $n/m$ and $m/N$. The first amounts to a convex cone. The second is a difference of two square cutoffs, since $m$ is the larger coordinate. Changing the cutoff by a bounded amount to put both variables on the same residue-grid square costs $O(N)$ original pairs. These partitions approximate fixed $m/N,n/N$ rectangles by finite unions with arbitrarily small boundary loss. Equivalently one can use the slope and scale partitions throughout. This supplies the stated cell cancellation. For tests involving finitely many projective coordinates discard high simultaneous divisibility at those primes and use a fixed residue class on the rest. The exceptional proportion tends to zero as the discarded powers grow. Uniform approximation then handles the continuous slope test.

For every pair of distinct positions $i,j$ with remaining index $k$, the multiplier $\omega(P_i/P_k)\chi(P_j/P_k)$ has slot characters $\omega,\chi,(\omega\chi)^{-1}$. If the two leg characters are pretentious so are all three. Otherwise one leg is aperiodic by [Frantzikinakis, Proposition 4.1](https://arxiv.org/pdf/2503.15175#page=15), and the four linear factors $m,n,m+n,m-n$ in the theorem are pairwise independent. The constant $2$ and the bounded multiplier on the irreducible norm fit that statement. On each fixed cell the two-test error after replacing the indicated coset input is bounded by one $L^2$ norm and one supremum norm. This also works on the auxiliary extension when the stationary test is only bounded. The cell criterion for a single coset is the ordinary criterion after twisting the representation. Radial truncation preserves the twisted test.

## Homogeneous kernels

After weighting the joining by the mass off the sparse group, conditioning on all $W$-coordinates and the invariant mark gives Haar there by the homogeneous result of the moving-label paper. On an arbitrary tower successor, conditional on the old data $U$, the values $e_{al^2}$ for distinct positive ratios $l$ are orthonormal. For a fixed list entry $F_N$, writing $p_l$ for the sample mass, conditional Bessel gives
\[
 \sum_l p_l\big|\mathbb E(F_N e_{al^2}\mid U)\big|
 \ \le\ \sqrt{\max_l p_l}\,\mathbb E(|F_N|^2\mid U)^{1/2}.
\]
Integration on the finite-measure cutoff costs only the measure of that cutoff and the uniform bounds. The tail cutoff is fixed first by tightness of translates of the support in $W$. The list tolerance can then absorb the square root of its measure. The ratio map $2x/(1-x^2)$ on $0<x<1$ has nonatomic limiting law, so the right side tends to zero. This induction uses exactly the stated approximation. It excludes the homogeneous Haar-coordinate example in note 130. The affine projection proof on a relative square is then legitimate because each of its state marginals is still dominated.

## Passing to finite-dimensional fields

The norm of a pretentious Hilbert--Schmidt field over an intermediate factor $V$ is pretentious by the Lipschitz estimate. Truncating this norm and applying positive spectral cutoffs to $K K^*$ gives bounded-rank fields of integrable trace. For a rank bound $m$ and a cutoff over a finite-measure subset of $W$, the integrated trace-norm difference of two translates is at most $\sqrt{2m}$ times the Hilbert--Schmidt difference in $L^2$ times the square root of twice the support measure. Consequently the finite-rank diagonal is $W$-measurable. For projections its value is the rank by conditional integration over $V$. The frame bounds and the multiplicity estimate in the earlier kernel proof therefore remain valid. The diagonal is only needed locally for general finite-rank fields.

A function orthogonal to all the projection ranges remains orthogonal after cutting its conditional norm on $V$. Its relative tensor square is then orthogonal to the pretentious fields by the positive spectral cutoffs. Given a bounded successor test, localize both on a common finite-measure set of $W$. Under translation the omitted tail costs at most the conditional norm bound times the test bound times the tail measure. On the fixed larger set each list entry has a tensor square with uniformly bounded $L^2$ norm. Pairing it with the averaged translates of the cut tensor square shows that the squared conditional pairings tend to zero. Cauchy--Schwarz on the fixed larger set absorbs the varying coefficients. This proves precisely the needed containment in the span of ranges. Equality of the successor and that span is unnecessary.

## Independence at the first failing layer

At the first failure the chosen slot can be centred over $V$ by minimality, and both partners centred over $C$ by the mixed calculation. Conditional on the slope and all $W$-coordinates the pair laws are products. After the further conditioning on $v_i$ the two opposite states still have their product law by the same minimality. Thus the conditional expectation $L_p$ between the indicated Hilbert spaces is a contraction.

For rank at most $m$, the partial trace of $L_p E L_p^*$ is positive with trace bounded by $\operatorname{Tr}E$. For two translated projection inputs, the output difference in Hilbert--Schmidt norm is bounded by $\sqrt{2m}$ times their Hilbert--Schmidt difference by trace duality. Conditional Jensen and the constant marginal densities yield the integrated bound. The quadratic form on the conjugate opposite input is exactly the sum of the squared partial pairings with a frame. The projection and replacement operations may therefore be performed in one position at a time, approximating the projected vector by bounded sections before changing the next one. This handles possible unboundedness of an orthogonal projection. Applying the same procedure with an opposite slot as starting slot now only uses conditioning over $W$.

The null module in the first leg need not be perpendicular to $W$ when there is escape of the base. If $f$ is in it, its projection to $W$ still vanishes against every pair, since the mixed calculation projects both partners and the resulting integral equals the test of $f$ against those two projected partners. This proves invariance under projection to $W$. Together with containment of $L^2(C)\ominus L^2(W)$ it suffices for the compression off the null module to preserve perpendicularity to $C$.


## Auxiliary counting bundle and invariant tensors

Independent counting on the labels over $w,w,v$ gives the stated product norm bound with the square root of the constant marginal density. The strong limits on the three label bundles also act on the product by this bound. The reference choice may be repeated after fixing the modules because all tests have the same previously fixed subsequential joining. The balanced shift formulas on the full product use the quotient of two independent sampled times, so the new maximal spectral type may be incorporated in that comparison, as in note 64. Conditional on a component, fixing one typical reference then leaves only individual-slope exceptional sets. This is exactly the hypothesis for the subsequent coupled choices in the contraction theorem.

On the counting extension the integral against $\psi$ is bounded in $L^1(Y)$ by the product of the two $L^2$ norms. Equivariance and the cell criterion on Lipschitz truncations imply that any pretentious vector is a function of the counting extension alone. Componentwise single-coset spaces are handled by spectral projection onto the Borel relation of two characters differing by a pretentious character, with the component maximal type as in the earlier argument. A nonzero vector in the pulled module on those spaces would yield a nonzero $f_\psi$ for one bounded $\psi$ supported on a finite-measure set with bounded conditional mass over $w$. Such sets exhaust by taking separate bounds on support index and conditional mass. The cutoff on the other leg is justified by
\[
 \int_K \mathbf1_{\Omega\setminus K'}(T_{t/s}o)\,d\lambda(o)
   =\|\mathbf1_{\Omega\setminus K'}T_{s/t}\mathbf1_K\|_2^2.
\]
The cell cancellation on each component uses two $L^2$ norms and the bound of the stationary test, hence has an integrable majorant after localization. This puts $f_\psi$ in the null module, a contradiction. No assertion about absolute continuity of all component projections of the counting extension is needed here.

For invariant functions the component argument is on the drift joining itself, where all projections are individually positive finite multiples of the measure of $W$. Restricting to an invariant event and testing two finite-measure sets of $W$ shows their component masses have the corresponding ratio almost everywhere, by ergodicity of $W$ and integration on every invariant event. Taking a determining ring gives the result, and a zero component multiplier would give the zero measure. A pulled section therefore retains its spectral measure up to that constant. Multiplication by bounded base functions preserves orthogonality to each coset by testing against the same coset multiplied by the conjugate. Such products span densely in the pulled module. The same proof works for inclusion in the closed sum of a fixed countable family of cosets. Shifts preserve these properties by unitary equivalence.

The initial partial traces of a bounded invariant function on the independent triple are pointwise trace class with uniformly bounded trace, so their cutoffs have a global rank bound without integrable trace. For a leg outside $C$, restricting to the resulting finite-dimensional modules gives the contradiction by the tensor theorem. The slope substitution for the second leg is invertible, smooth in the real chart and acts by a projective integral unit matrix at the odd primes. At $2$ it gives an equivalent measure by covering the two charts with countably many local diffeomorphisms. This suffices for the coupled-slope identities. If only the stationary slot is outside $C$, pointwise contraction at a single useful slope is a nonzero bounded intertwiner. The target tensor product belongs to the countable coset space by using products on the two independent fibres. One may first truncate fibre norms and localize on finite-measure base sets, then pass to limits. Thus the indicated exclusion also works in this last case.

**Conclusion.** I found no other missing implication under the stated tower and full-support hypotheses, conditional on the earlier trivalent tensor theorem. The cell subdivision justification above is sufficient for the published scalar cancellation result.


## Source at 09:01 UTC

```text
6f79d3ab60e308ecaf24f8c492286150619e3bf88b9981983df677ce4599be64  exploration/lead-dec30/station-hom.tex
c59fa0e82b7fa8dff952f02aab7cc5c9c51919a5d9da48326a1c283e7793d503  exploration/lead-dec30/station-states.tex
```
