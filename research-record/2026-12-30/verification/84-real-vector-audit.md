# Simultaneous real displacements in codimension one

Verification worker, 2026-12-30 06:49 UTC. I checked the four sections on real vectors, restricted-class growth, duality, and the truncated extension. The claims pass this review conditional on the earlier norm-lattice, upper sieve, and scale estimates. Here are details of the parts sensitive to uniformity.

## Choice of the prescribed class

The norm of the logarithm on primes through \(e^{U/2}\) is \(\gg U\). Comparison of best slopes thus gives the uniform \(o(1)\) variation on \([U/2,U]\). Applying this comparison dyadically yields an \(O(1+\log(U/V))\) bound on the coefficient change down to scale \(V\), enough for geometric summation. For the clipped variant the interval \(U/4<\log p\le U/2\) has reciprocal mass bounded below, so two clipped approximations leave a common good prime. No union over the continuum of intermediate \(V\) is required.

In constructing the balanced list a functional which differs from an eventual common-prime value at only one admissible prime can use that prime in a single slot. Supplement that slot by an unused common prime at the eventual value. All other nonconstant tests on common primes can use fresh pairs. This guarantees variation along a generic line of the product of simplices, including when the witness is shared by several functionals. After division by \(a_j\) the arbitrary offset is constant as the slope varies. Thus shrinking the sector once controls all offsets. The prescribed prime powers have total modulus \(P\le X^{4\epsilon}\), and the common logarithmic contribution cancels up to rounding because of the three balance constraints.

A residue class at a nonprescribed prime power meets each norm lattice in a translate of the lattice multiplied by the class modulus. The resulting packing estimate, summed over powers, gives \(O(1/p)\) for \(p\le X^{1-\beta}\). For the upper sieve variant with an extra valuation-one condition at \(p\), dividing by that prescribed \(p\) precisely offsets lowering the cutoff for the large prime to \(X^{1-\beta}/p\). This is where it matters that the extra condition belongs to the same slot.


## Propagation and simultaneous estimates

In the restricted large-prime argument the primitive count loses factors bounded by \(P^2\) in the large-divisor tail. Dropping the class in the normalized pair count loses at most \(P^4\). The small-conductor cancellation is unchanged because the prescribed modulus is coprime to the sieve indices. A union bound over possible classes costs at most another \(P^2\), giving \(P^6K^{-1/10}\ll X^{24\epsilon-\beta/40}\) and hence a power saving. This permits dependence on the generator. Constants in the model mean bound are independent of \(\beta\) with the fixed list of prescribed primes.

In outward propagation prescribing \(q\) in addition to \(P\) uses \(Pq^2\le X^{\beta/10}\) by the choice \(a=1000/\beta\). On the reverse pass discard the exceptional \(q\)'s by reciprocal sum before taking the disjoint union of their good classes in each fixed slot. Rescaling the argument \(V\) by \(1/(1-\beta/4)\) converts the top interval estimate into the stated recursion. The number of inward steps to reach \(U/4\) is fixed. A hypothetical large increase in \(R(U)\) would leave positive reciprocal mass at \(\log p\le U/4\), \(w(p)>U/2\). That contradicts the clipped bound as well as the original second-moment hypothesis.

The comparison of the two weighted logarithmic slopes gives \(U|d_U-d_{aU}|\ll V(aU)\). Fixing the same balanced choice with and without the extra \(q\) is essential. It gives the same three means up to \(O(|G(q)|/q)\), covered by the defining norm. A uniform bound for their affine combination on half the mass controls its values on the entire compact support, since the distribution of \(s^2\) has no atoms and the normalized class laws converge uniformly as their mesh shrinks. The lower bound on \(|a_i|\) now gives the required individual estimate.


## Dual scale step

At this step the number \(a\) and the polynomial growth exponent are fixed before the new choice of \(\beta\). The test range \(p\le e^{\delta T}\) with \(\delta=10^{-4}\) remains independent of the latter choice. The fourth moment of the test is \(O(M_T^4)\) by expansion, and the \(L^2\) estimate on the displacement after subtraction is uniform by the same two-point affine interpolation. Hölder therefore gives the stated \(O(\beta^{1/4})\) loss on the small bad set.

For different slots the shifted line discrepancy for the class modulo \(P\) has error \(O(1+\sqrt K/(P\lambda_\ell))\), with no nonzero samples when the original shortest vector already exceeds the outer support. Dropping the class in absolute counts gives the stated \(P^2\) loss for mean discrepancies. The normalized second moment costs at most \(P^4\), and summing over possible classes adds \(P^2\). Both \(P^6 K^{-1/2}\) and \(P^2X^{8\delta}/R\) are power savings in this range. The diagonal slot estimate for \(pq\le X^{1-\beta/2}\) follows from \(P^2p/(X/q)\ll X^{8\epsilon-\beta/2}\). For the boundary \(pq>X^{1-\beta/2}\), \(q\le X^{1-\beta}\) forces \(p>X^{\beta/2}\). The \(p^2\) events are negligible, while on the valuation-one classes the cofactor variant applies with parameter \(\beta/2\). Summation costs \(O(\beta(1+|\log\beta|))\), within the allowed error. The replacement of the reciprocal tail has the same cost by splitting at \(X^{\beta/2}\).


The true residual is used only on \(w(p)\le\delta T\). The omitted fixed primes are restored by the coefficient bound \(o(M_T)\). Taking \(\beta\) to zero gives \(V(\delta T)=o(T+V(aT))\). Choosing \(\eta\) smaller than both geometric thresholds in the iteration forces \(V(T)=o(T)\). The weighted shells \(U/2<w(p)\le U\) have bounded reciprocal mass by the clipped exceptional estimate. The resulting first moment on retained primes therefore also works in the truncated case. Repeating the balanced construction with all functionals gives simultaneous escape. The limiting law uses the additive subgroup of character labels for which the projected homomorphisms are logarithmic on the relevant primes. The remaining modes vanish weakly by the change of height variable used in the real suspension.


## Source at 06:49 UTC

```text
cd93ccb978957917a4d05fc5b330fa319c68b54061d46d184a7e46594af64e29  exploration/simplification-dec30/squares-real-vector-clipped.tex
1c3b7c7a380f99da51d31a47ac56b6923fff15704ee84698ff939973a4700e4a  exploration/simplification-dec30/squares-real-vector-dual.tex
a06d03c33087fc5b0bbb910bdd669e99d85c09e375087716f079d8e8dd0580c0  exploration/simplification-dec30/squares-real-vector-growth.tex
4e865c5f73d31cf75befbbb98d2d42f07f89513558d0b108b649cfd54781bbb6  exploration/simplification-dec30/squares-real-vectors.tex
```
