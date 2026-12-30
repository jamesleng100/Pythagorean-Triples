# Compact product route for eliminating finite torsion

Verification worker, 2026-12-30 06:58 UTC. I checked the proposed proof structure in torsion-plan.md. I do not see an obstruction in the plan after the following details, especially the topology of the valuation lifts. This is a review of an outline, separate from the independent graph approach.

## Simultaneous lifting

A finite-order spectral coset admits a finite-order representative. Indeed if \(\gamma^n\) is pretentious, remove the \(n\)th roots of its real parameter and residual prime errors prime by prime, taking principal angles. The remaining \(n\)th power has finite image, extending the Dirichlet character by arbitrary finite-order parameters at its conductor primes. This does not require a pretentious \(n\)th root of that Dirichlet character.

Smallness on \(A\) alone does not supply the needed topology for lifts on \(Y\). Instead take finite-order representatives \(\gamma_\alpha\) of each of the finitely many spectral cosets of \(Y\), taking the trivial one on \(A\). Consider
\[
 H^\sharp=\overline{\{(T_q|_Y,(\gamma_\alpha(q))_\alpha):q\in D\}}
 \quad\text{and}\quad
 R(q)=\bigoplus_\alpha\overline{\gamma_\alpha(q)}
                                     T_q|_{H_\alpha}.
\]
The homomorphism \(H^\sharp\to\overline{R(D)}\) is onto by subsequence selection in the finite phase coordinates, and is proper and open with finite kernel. In fact convergence on all twisted summands and convergence of the twists gives convergence of the underlying Koopman operators with their inverses, and the limits are automorphisms. Two lifts over the same base shift differ in their action on \(Y\) by an element of the finite coset rotation group \(K\), by the rank-one argument.


The Euler multipliers of \(R\) lie in its strong closure almost everywhere for the leg law by joint spectral approximation, hence for three independent copies. The latter law is absolutely continuous against the product reference. Membership is invariant under rational translation, so it holds for almost every reference point by the nonsingular ergodicity theorem. For any fixed element of the real, unit or finite valuation subgroups, translation of the reference is nonsingular. Taking differences therefore gives its multiplier in the closure. The real and compact unit actions are continuous there by dominated convergence since each individual spectral character has finitely many unit parameters.

For any fixed small neighbourhood in the twisted representation, the valuation-only shift at \(p\) belongs to that neighbourhood outside a set of primes of finite reciprocal sum. Take finitely many tests determining the neighbourhood. For their finite spectral measures discard sets of arbitrarily small mass until the total weighted squared residual angle is uniformly bounded, using pretentiousness. The integrated prime errors are then summable with weight \(1/p\), and the discarded measures cost a uniformly small error. Lifting in \(H^\sharp\) now gives genuinely small available lifts. A sufficiently small compact unit tail has a homomorphic lift by local uniqueness for the finite kernel. This construction avoids any assumption that strong convergence on \(A\) alone controls an arbitrary lift on \(Y\).

## The four-pair coupling

For a nonzero \(h\bmod p\), write \(Q=\mathbb F_p^{\times2}\), \(D=Q\cap(1-Q)\) and take \(x,y\) with \(x,y,x+h,y+h,x+y+h\in Q\). Put \(u=(x+h)/(x+y+h)\), \(v=x/(x+y+h)\). Then \(u,v\in D\) and \(u-v\in hQ\), with inverse given by \(x=hv/(u-v)\), \(y=h(1-u)/(u-v)\). Every pair of the four variables has a uniform incidence law between subsets of positive density, with condition that a difference is in a given quadratic class, after reparametrization.

For example \(x,u\) require \(1-xu/(x+h)\in Q\), and \(x,v\) require \(1-(x+h)v/x\in Q\). The other two cross pairs follow by symmetry with \(u,v\) replaced by \(1-v,1-u\). The one-variable count gives marginal errors \(O(p^{-1/2})\) in supremum norm. The normalized incidence operators on centred functions have norm \(O(p^{-1/2})\) by the additive Fourier transform of the quadratic character, restriction to subsets of fixed positive density and the same marginal estimates. Subtracting the sum of the four marginal errors from the weight one therefore leaves \(O(1/p)\) errors in the marginal \(L^2\) norms. The new weights are uniformly \(1+O(p^{-1/2})\), so the centred \(x,y\) operator still has the indicated norm. When \(h=0\bmod p\), only the \(x,y\) mixing is needed and all marginals are already exact. Independent uniform higher digits give the desired lifts because each slope ratio is a unit local coordinate in one variable.

To handle equality in a potentially nonsmooth quotient, take the stationary four-step walk from \(x\) through \(y,x',y'\) to \(x''\). At a single prime the one-step density relative to the product of its marginals is uniformly bounded. Its centred operator has bounded Hilbert–Schmidt norm, so the four-step density differs from one in \(L^2\) by \(O(p^{-3/2})\), using three centred operator norms. Product densities give total variation close to independence over a sufficiently far tail. Along the walk equality holds at every edge with high probability, by the two good slope requirements at each step, hence the endpoint classes agree with high probability. A heavy class exists by Fubini for the Borel equivalence relation on representatives. The same argument applies to the pair \(x,x+h\) with Haar \(h\), where the exact one-coordinate marginal follows by multiplicative transitivity and the diagonal mass is \(O(1/p)\).


For additivity, after conditioning on \(h\), let \(N_{h,k}\) be the number of \(x\) with all three square conditions. Its mean over \(k\) is \(N_h|Q|/p\). For each admissible \(x\), its covariance with the indicator \(x+h+k\in Q\) is \(O(1)\). Indeed summing over \(x'\), the off-diagonal two-point count differs from \(|Q|^2/p\) by \(O(1)\) before normalization in \(k\), and the single diagonal costs \(O(1)\) after normalization. Expanding the reciprocal around the mean now has relative averaged error \(O(1/p)\) since the generic fluctuation is \(O(\sqrt p)\) and there are only two exceptional \(k\). This is summable after squaring the density error. The other pairs follow by reversing or permuting the three points. The proposed linearity correction applies.

A universally measurable representative of the heavy class may be replaced by a Borel one almost everywhere in Haar measure. For each fixed \(h\) the modal difference uses \(t,t+h\) distributed by Haar, so this replacement does not change it. The corrected homomorphism can again use a Borel representative almost everywhere for the operator tests. Equality of two class-valued additive maps is determined on a conull set because its difference vanishes on all differences of that set. This justifies the Borel tests by integration. On the tail ring, when checking rational translations in the unitary criterion, clear the denominator first. Multiplying by the square of the stripped unit of \(q\) and by \(q^2\) agree after this clearing outside finitely many prime coordinates. Each fixed-prime derivative has already vanished on the noninvariant component.


The final rare-event Bessel argument should be applied after restricting to a finite cylinder with conditional success arbitrarily close to one. If no outside fibre admits both a successful all-unit slope and a successful first-leg valuation-one slope, then the conditional success probability on the latter event is at most the probability of outside data with zero conditional success on the all-unit event. This is small uniformly for large \(p\). Thus the corresponding normalized centred valuation indicators have correlations of magnitude \(\gg p^{-1/2}\) with the success indicator. Orthogonality and Bessel show that the bad primes have finite reciprocal sum. This supplies primes in the required arithmetic progressions with available small lifts.


## Source at 06:59 UTC

```text
9d5a88a250f23fccc524b2bce524b22f52b4a8f4c1485e808edaea6f0e71e4b9  exploration/lead-dec30/torsion-plan.md
```
