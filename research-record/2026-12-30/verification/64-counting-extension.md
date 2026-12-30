# Counting measures and componentwise spectral cosets

Verification, 2026-12-30 05:55 UTC. This review concerns scalar-labels.tex and scalar-infinite.tex.

## Disintegration

For a standard $\sigma$-finite space the probability defined by a strictly positive integrable weight has the same null sets. Disintegrating this probability over the invariant factor and dividing the conditional probabilities by the weight yields a measurable family of $\sigma$-finite measures integrating to the original one. For each fixed time and each finite-measure set in a countable generating ring, invariance on the whole space tested against invariant bounded functions gives equality of the two conditional masses almost everywhere. Take a common conull set and use a countable finite-measure exhaustion. The measures are then invariant.

For ergodicity the proposed lazy Markov operator has detailed balance, since the weight times the move probability is $c_q\min(w(x),w(T_qx))$. Its fixed space consists precisely of invariant functions. The energy is the positive weighted sum of squared increments, each move having positive weight. This holds also on the conditional probabilities by the established component invariance. The mean ergodic theorem and a countable generating family give a subsequence of Cesàro averages converging in component $L^2$ almost everywhere. On the components the limits from the original invariant factor are constants, proving ergodicity by density.

The componentwise coset space is measurable without choosing any system of coset representatives. For a component maximal spectral probability $\sigma_\omega$, the Borel test $\sigma_\omega(\xi\mathscr P)>0$ picks precisely the union of the countably many positive-mass cosets. Joint measurability follows by integrating the Borel relation on pairs, and the spectral projection with this parameter is measurable by functional calculus and a monotone class argument. This does not assert that a countable list of cosets covers all components simultaneously.

## Fibre kernels and vanishing on the leg

On $\widehat\mu$ the pairing
\[
    (F,\psi)\longmapsto G(x)
       =\int F(l,x)\psi(l)\,d\lambda_{a(x)}(l)
\]
has $L^1(X)$ norm at most $\|F\|_2\|\psi\|_2$. It intertwines simultaneous transports by the given equivariant fibre measures. If both inputs pass the same-cell criterion, the output has small same-cell $L^1$ differences by the two product bounds. Bounded Lipschitz truncations then have small same-cell squared $L^2$ differences. Thus $G$ is measurable over $A=\mathcal P(X)$. Testing with all $\psi$ and all bounded functions of $x$ centered over $A$ gives the claimed identification of the full pretentious space with $L^2(L)$. The pullback inclusion is immediate from the probability fibre law in $x$. The density needed for the converse follows by restricting first to finite-measure sets in $l$, taking bounded rectangle products, and centering over $l$.

On each component the scalar base has pretentious spectrum. Twisting a representation by $\bar\gamma$ gives the same-cell criterion for a coset $\gamma\mathscr P$. Radial truncation commutes with scalar phases, hence preserves this criterion and is dense in the coset space. Products of the resulting bounded functions with bounded square-integrable functions of $l$ pass the twisted criterion by the two norm estimates. Exhaustion extends this to all bounded base multipliers.

In the leg theorem it is important to consider the null space $\mathcal N_i$ tested against every bounded multiple by an $A$-function. This makes the null space a closed invariant $A$-module, so the asserted complements and the corresponding pointwise fields are well-defined. Conditional centering of $\psi F$ over $l$ follows from membership in the pulled-back module orthogonal to $A$. Hence $\psi F$ has no pretentious projection globally, and also on almost every component by disintegration of this fixed spectral projection. Its remaining spectral support is on countably many nonpretentious cosets separately on each component.

For localization of the second leg test, if $r'=P_j/P_i$ then
\[
 \int_K \mathbf1_{L\setminus K'}(T_{r'}l)\,d\lambda(l)
 =\|\mathbf1_{L\setminus K'}\,T_{1/r'}\mathbf1_K\|_2^2 .
\]
The reciprocal leg law yields a tight family of translates of $\mathbf1_K$ in $L^2(L)$ by the pretentious Euler limit. Finite-measure exhaustion is uniform on compact subsets in $L^2$, and the norms of the translates are fixed, so the averaged error can be made arbitrarily small. This is why the localization uses the opposite leg. The estimate on a fixed grid follows by bounded domination in a larger triangle.

After localization two inputs are square-integrable and the remaining input is bounded. On each component approximate the distinguished test by a finite sum of single nonpretentious coset vectors. For each of these the spectral cell estimate holds in $L^2$ without requiring a pointwise bound on that vector. Anchoring at the hypotenuse allows Cauchy–Schwarz against the second $L^2$ vector times a bounded function. The scalar cancellation on each fixed cell kills the resulting norm, since the distinguished coset is nonpretentious regardless of the spectral measure of the opposite test. The component bounds integrate by Cauchy–Schwarz on the product of the two component norms. No componentwise choice of coset representative is required in the resulting dominated-convergence argument.

It follows that every integrated $f_\psi$ in the proof belongs to $\mathcal N_i$ as well as to $\mathcal W$, hence is zero. Given a finite-measure exhaustion $E_n$, allow the index of $E_n$ and the bound on its conditional mass to vary independently, then take finite increasing unions. Each fixed $E_n$ has finite conditional mass almost everywhere by integration. Bounded rectangle products on these restrictions are dense, proving the desired contradiction. This procedure avoids the need for the projections of individual ergodic components to have absolutely continuous marginals on $A$.

## The common reference on the three counting bundles

Finite sums of products on the three bundles with bounded fibre $\ell^2$ norms are dense by taking finite sections and bounded rectangle multipliers on the probability joining. For a single replacement in such a product, summation over the other two independent label coordinates bounds the $L^2$ error by the norm in the original bundle times their fibre bounds. This estimate is uniform under simultaneous translations because those transports permute the coordinates. It proves pretentious spectrum on the total counting extension by the same-cell criterion.

The strong limits defining the individual shifts use a maximal spectral type including $A$ and all three pre-existing label bundles. On each counting bundle the positive unitaries and their inverses induce measure-preserving automorphisms, as in the earlier Euler construction. Multiplication by a uniformly bounded sequence of base functions converging in $L^2(A)$ converges strongly on a fixed vector by truncating its fibre norm. This identifies the base maps of the label automorphisms. They are bijections of counting fibres almost everywhere by applying the identities to a countable enumeration of partial sections, and using the inverse. The product estimate now gives strong convergence on the full counting extension. Commutation with every invariant indicator passes to this limit, including indicators outside $L^2$ when regarded as multiplication operators. Disintegration therefore gives componentwise preservation for almost every individual slope.

The balanced formula is essential. A maximal spectral measure for the total extension may depend on the initially chosen reference slope. For a pair of independent actual samples the common reference cancels from their quotient. For every fixed pretentious character, the centered finite scalar multipliers converge in mean square on the chosen coupling by the finite-cutoff slope convergence and the two separate tail estimates. This statement does not depend on a prior choice of maximal spectral type. Bounded convergence therefore permits integration against the maximal type of the newly formed extension. The quotient identifies the previously obtained strong pair limit with the spectral multiplier at the difference of local parameters.

After disintegration and one Fubini choice of a typical auxiliary reference on each chosen component, every individual shift is a spectral multiplier times the same fixed unitary commuting with $D$. This is an almost-everywhere assertion in just one slope. It therefore remains valid for any coupling whose individual marginals are absolutely continuous, without any joint absolute continuity. The common unitary cancels in every balanced composition. The scalar cutoff products give the multiplier at the resulting sum on the component since the individual centered series converge almost surely. Both differences of the same two-slot type and the final output of the graph are balanced. Thus the disintegration and translation comparisons in the projective lift lemma remain available.

## Localizing the graph on an infinite component

Choose a finite positive-measure set $K$. The support point $a^0$ for the truncated unit tensors has pointwise norm $\mathbf1_K$. Approximate shift control in $L^2$ for $\mathbf1_K a_\theta$ therefore controls the exceptional points of $K$ which leave $K$, by taking norms. Once the graph and error tolerance are fixed, a finite-measure exhaustion gives one set $J$ for a positive subset of the admissible slopes on which the $Y$-shift sends all but at most $\epsilon^2$ of $K$ into $J$. Composing with each path shift costs only the previously estimated exceptional measure, by preservation. The commutator estimate for $\mathbf1_J B_l$ thus tests the actual frame at every needed point outside a set of small measure. The endomorphism sections on $J$ have the required finite-coset support by whole-subbundle membership.

The open contraction is formed from the full tensors, so equivariance is exact everywhere modulo null sets. Testing a positive subset of $K$ only serves to certify nonvanishing. Its norm is constant by ergodicity, even if the component has infinite mass. The normalized matrix field consequently gives a unitary on the full $L^2$ space of sections. All the projective arguments use these operators on a separable Hilbert space and have no requirement that the pointwise unit tensor itself be in $L^2$.

**Conclusion.** I find no failing implication in these two sections. The finite support restrictions in the second-leg estimate and the balanced-sum comparison on the individual components address separate potential problems.


## Sources at 05:57 UTC

```text
fb0940138931f56841612043a0691aa2a24fa000dcb09f3a955a51f404c45ead  exploration/lead-dec30/scalar-labels.tex
befac2d79d08da199fad38f37ac86e06c07461c27d0a410b31bd83d97ad45cc1  exploration/lead-dec30/scalar-infinite.tex
```
