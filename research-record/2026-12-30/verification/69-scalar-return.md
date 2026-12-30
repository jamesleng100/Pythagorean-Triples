# The scalar inverse over the two spectral factors

Verification worker, 2026-12-30 06:10 UTC. I checked the projection and matching argument in scalar-orbits.tex and the proposed joining construction in scalar-return.tex under the earlier results reviewed in notes 51, 54 and 65. A smoother truncation yields the estimate $\|f_i\|_{{\rm ret},F}\ge\delta_F^3$.

## Projection of the counting bundle

A graph of positive measure in the active rationalized bundle $J$ returns at positive upper frequency after some fixed rational rescaling. Scalar cancellation off the pretentious spectral subspace holds also for the unitary representation on $L^2(J)$ by the spectral theorem. Thus the essential union of the supports of that subspace contains every graph, and hence exhausts the countable bundle. A countable dense subset and cuts away from zero give a finite-measure exhaustion of the space by pretentious indicators. Indeed bounded Lipschitz operations fixing zero preserve the same-cell approximation, and cuts away from zero are obtained in $L^2$ by approximation. On the exhaustion pieces the algebra and monotone class argument then identifies the pretentious spectral subspace with the entire $L^2$ space of a factor $W$.

To check the inclusion of $A$, fix a bounded member supported on $C$ of finite measure and an $A$-multiplier. Subtract two translates of the product and split the error between the member and the multiplier. Changing variables in the multiplier term to fix $C$ leaves a weighted difference of two translates on $B$ with weight $\#C_b$. Truncating this weight has uniformly small cost by boundedness, and on every fixed truncation the cell criterion for $A$ applies. The same argument with an invariant multiplier requires no truncation because the multiplier difference is zero. This justifies both $A$ and the orbit size as functions on $W$ by using the exhaustion.

For every finite-measure set in $W$, summing its pulled-back indicator over orbit labels gives an integrable function on $B$. The $L^1$ difference of two translates is at most the squared $L^2$ difference of the original translated indicators. The bounded Lipschitz truncations have the cell property, so this function belongs to $L^1(A)$. Use the countable ring of intersections of a determining algebra with exhaustion pieces. Then the counting pushforward at $b$ and its conditional average at $a$ have identical restrictions on every finite piece, simultaneously almost surely, by uniqueness for finite measures. This supplies a counting measure with finite integer multiplicities over $a$, with all multiplicities realized at almost every $b$ over $a$. Existence of a measurable enumeration follows by finite-measure restriction and enumeration of the atoms. Invariance follows by disintegration with the countable time group. In particular the projection formula with denominator $n(w)$ is exact.

## A weighted matching estimate

For one position let $u_i=|c_i|^2$ on the active set, zero elsewhere. Then $\int u_i\,d\tau\le1$, and $m_i(w)=u_i^*(w)/k(w)$ satisfies
\[
             \sum_{w\in W_a} n(w)k(w)m_i(w)\le1.
\]
Given a measurable $\phi:W\to[0,1]$, let $f_i^\phi$ have coefficients $\phi(\pi(b,O))c_i(b,O)$ on the active set, with all other coefficients zero. Then
\[
 \limsup_N\mathbb E_N
        |C_{m,n}(f_1,\ldots,f_i^\phi,\ldots,f_3)|^2
                    \le \|\,|\phi|^2m_i\|_\infty.
\tag{1}
\]
Only a single position is changed. The conditional $L^2$ bound of one at each input remains true. The matching formula applies to bounded test functions first, and to the modified function by $L^2$ approximation with bounded partners. The true scalar integral and the matching series each change by at most the $L^2$ cost times the two fixed supremum bounds. This also proves that $\phi=1$ reproduces the original averages up to vanishing scalar mean-square error by removing the inactive terms and using the canonical characteristic estimate.

For (1), use Cauchy–Schwarz at a third slot of the matching while retaining the designated position $i$ and any other position $j$. Squaring gives the nonnegative sum of $|\phi|^2u_i u_j/k$ along the matches, with the zero orbit included. Extend to all aligned pairs, using negation when one of $i,j$ is the hypotenuse. Integrating at the $j$-coordinate gives the pairing of $u_j^\pm$ with the averaged translate of $(|\phi|^2\circ\pi)u_i/k$ at $P_i/P_j$. The separated scalar estimate kills the orthogonal complement of $L^2(W)$ in this average. The projection of the input equals $(|\phi|^2m_i)\circ\pi$, which proves (1) since $\int u_j^\pm\le1$.

## Conditioning and the kernels

For the signed average use a weight of modulus one that is constant within each scale. For the root mean square average with positive upper limit normalize the conjugate integral by the root mean square at that scale. Its $L^2$ norm is one and it is bounded uniformly on a subsequence. In a joint limit of states and weight, $b,p$ are independent over $u$ by the scalar tower result. Indeed a $B$-test centred over $F$ against the product of two opposite tests gives zero, also after any continuous multiplier of the weight, by the signed or the mean-square result as appropriate. One can multiply the first test by a bounded $u$-function while preserving centering, giving conditional independence upon extension from these product tests.

The conditional law $\eta_{b,p}$ of $x$ given $b,p$ can therefore be used with $b,p$ sampled independently over $u$. Its marginal after averaging $p$ is $\mu_b$. In particular identities for $\mu_b$-almost every $x$ are available also inside this kernel for almost every relevant $b,p$. All orbit and time assertions can be taken simultaneously by countability. No equivalence between $\eta_{b,p}$ for individual $p$ and $\mu_b$ is required.

The lift of the monomial character to the rationalized group is valid on every orbit, with zero first coefficient outside actual admissible orbits. On actual admissible orbits it is the normalized basis vector divided by $\sqrt k$, up to a unit scalar depending only on $j$. The translation of this law under $d$ is common across the whole $B$ fibre for each $j$, by the transport proved in the one-point theorem. Although the measurable representative may change by a scalar, the conditional difference uses the same representative twice. Its phase cancels before the summation over the $n(w)$ lifts.

The resulting $\zeta_{w,x,p}$ transforms homogeneously by $d^2$ on the independent product of $x,p$ over $u$. Differencing against a second state $x'$ sharing the parameter $p$ and then integrating $p$ gives a positive semidefinite first coefficient on the relative square over $F$. The shared parameter matters here. Its effect is to give an $L^2(\rho_u)$ norm after pairing with $f_i$. For any measurable $w(u)$ one can lift the chosen graph on every positive-measure restriction to a graph over $B$ by selecting a single orbit in its preimage. The return of the lifted graph implies a return of the kernel at the projected $F$ point. The return event at $F$ therefore has at least the corresponding probability at $B$, which proves recurrence. A measurable choice common to all restrictions is unnecessary.

If $B_w=\sum_{\pi(b,O)=w}c_i(b,O)\Phi_O$ on active terms and $L_w=\mathbb E(B_w\mid u,p)$ in this joining, the first coefficient $z_{w,x,p}$ of $\zeta$ satisfies
\[
  \int f_i(x)\overline{z_{w,x,p}}\,d\mu_u(x)
              = L_w(u,p)/(n(w)k(w)).
\]
Indeed the two $\sqrt k$ denominators come from integrating the first factor at $x$ and the second at the conditional test point of law $\eta_{b,p}$. The remaining $1/n$ comes from the uniform choice of lifts at $b$. Consequently
\[
  M(u)=\sup_w\frac{\|L_w(u,\cdot)\|_{L^2(\rho_u)}}{n(w)k(w)},
             \qquad \|M\|_{L^2(\xi)}\le\|f_i\|_{{\rm ret},F}
\tag{2}
\]
by measurable enumeration. The supremum is even attained almost surely. Conditional Jensen and the orthogonal sums at each $b$ give $\sum_w\|L_w(u,\cdot)\|^2\le1$, so a positive supremum is a maximum, while the zero orbit is always available.

## Cubic estimate with constant one

Fix $r>0$. Use light multiplier $\phi=(1-m_i/r)_+$ and heavy multiplier $\psi=1-\phi$. Formula (1) gives light cost at most $2\sqrt{r}/(3\sqrt3)$, since $t(1-t/r)_+^2\le4r/27$ for $t\ge0$. For the heavy term,
\[
       \sum_w n(w)k(w)\psi(w)\le 1/r
\]
by the coefficient budget. Therefore, conditionally in $u$,
\[
 \left\|\sum_w\psi(w)L_w(u,\cdot)\right\|_{L^2(\rho_u)}
                \le M(u)/r.
\]
The sum represents the conditional expectation of the weighted input by $L^2$ convergence, first on finite truncations and then by the orthogonal coefficient bound. Pairing it with the opposite tests and mark costs at most $\|M\|_2/r$ by Cauchy–Schwarz. Thus
\[
 \delta_F\le\frac{2\sqrt r}{3\sqrt3}
                 +\frac{\|f_i\|_{{\rm ret},F}}{r}.
\]
When $\delta_F>0$ choose $r=3\delta_F^2$, obtaining $\|f_i\|_{{\rm ret},F}\ge\delta_F^3$. The case $\delta_F=0$ is automatic. This also allows $r>1$.

The proof provides a sufficient characteristic factor by the kernel ranges. It does not prove the converse null-space statement on the smaller base $F$. The step in the conditional theorem using $M(X\mid B)$ cannot directly be repeated over $F$.


## Source at 06:11 UTC

```text
181c1e08286e30b91573eb5abc5ad00b9dedfc18b9f14f86dbd4df00adfd634a  exploration/lead-dec30/scalar-orbits.tex
878937a19184b4b9a41cf3b0adc4e2c409e9ac97b4c7e9fa887c543b2b65a54d  exploration/lead-dec30/scalar-return.tex
852e43a30f0afd734485ee10713465c0117fe31247f5ddedc9f8653ebc20ceb8  exploration/lead-dec30/scalar-tower.tex
```
