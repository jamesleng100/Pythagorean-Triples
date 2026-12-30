# Review of the common rational lift

Verification worker, 30 December 2026, 15:48 UTC.
This concerns the five simplification drafts from
squares-digits-lifts through squares-digits-lift-return, using
the higher-digit lemmas reviewed in #231. I found no substantive
gap. In lift-return immediately after (*) one phrase should
say that the coefficient of \(Z_m-Z_n\) in the modulus
\(2b\) factor is fixed. Its exponential is a product of row
phases, since these two labels may still vary arbitrarily.

## Finite group and oscillatory kernels

* Orthogonality for the nondegenerate alternating form on
  a group of size \(T^2\) gives the weighted fourth moment
  with prefactor \(C_1T\) as stated. Removing points carrying
  mass below \(c/T\) costs at most \(4c/T\) in the sum of
  products. The remaining quadruples have count \(\gg T^3\)
  since each product is \(O(T^{-4})\). Lifting one representative
  per coordinate costs a factor at most \(16\) by splitting the
  sums into carry classes. The two theorems invoked are precisely
  the quantitative small-doubling extraction and the bounded-rank
  proper progression containment in [Shao, Theorems 1.4 and
  1.2](https://arxiv.org/pdf/1308.2247). Their hypotheses apply in
  \(\mathbb Z^4\). The passage to a progression cannot lose
  the lower density, since each retained point has mass
  \(\ge c/T\).
* If the cut norm remains positive, the scalar bilinear
  coefficient test follows on freezing every coordinate except
  one on each side. The bound on the number of crossings at
  step \(\delta\) also works when \(L_a/L_{b'}\) degenerates.
  Indeed after division by \(L_{b'}\), the terms other than
  \(O(1/(L_aL_{b'}\delta))\) are
  \(O(1/L_a+1/L_{b'}+\delta)=o(1)\). Fixing residues and
  short normalized intervals is sufficient by antisymmetry.

* In the congruence kernel the mixed cubic coefficients
  are \(-2AJ_0^3\) on \(X^2Y\) and its negative on
  \(XY^2\). Hence the order-three difference has the stated
  leading coefficient \(4AJ_0^3\). The extra factor from the
  following degrees is a multiple of \(J_0/2\) after this
  coefficient has been factored out. In particular the
  argument works at two. If the required new denominator
  is bounded over \(D\), the change of modulus to \(2CD\)
  makes the cubic correction integral because \(B\mid
  4CDJ_0^3\). The fourth and higher terms vanish in the
  stated residue classes.
* Freezing the real denominator on intervals of length
  \(j^{-12}\) costs \(o(1)\) for both the lift and the
  largest allowed slope. In the moderate slope case the
  true Taylor remainders after subtracting the displayed
  terms have uniformly bounded derivatives in the compact
  variables. Discretizing \(V_m x_n\) uses the identity
  \(V_m x_n-t_m d_n/q=\{V_m\}x_n+
  (t_m/q)\{q x_n\}\). The fine joint coordinate mass
  follows from counting using just \(d_m,s_m\). For
  unbounded \(|u|/j^4\), the derivative after the two
  second-coordinate differences dominates every remaining
  real linear term off the indicated small diagonals, and
  the interval mesh is sufficiently fine.

## Transfer and order of choices

* Random congruence revelation on the small primes costs
  expected information at most the maximal reveal probability
  times \(\log|\operatorname{range}(V)|\). Indeed the
  summands in the conditional chain rule increase when
  extending the conditioning set of independent residues.
  The condition \((j!)^j\le\log N\) ensures the product
  through \(U_0=(j!)^{C_2+2}\) has logarithm \(o(\log N)\).
  The remaining large-sieve error after conversion to total
  variation costs \(O(1/j!)+o(1)\). The cut norm of a table
  depends only on the two marginal laws on each fixed pair
  of progressions.

* The localized lengths use width \(X/j^3\) and step
  \(2r\widehat Q\). The change of the deterministic modulus
  costs at most a factor \(L^{o(1)}\) in the error estimates.
  The ratio \(\widehat Q/\varphi(\widehat Q)\) is unchanged.
  In the selection of a slope the two small differences
  now cost \(j^6\) and the original row length contributes
  another \(j^3\), explaining the preliminary \(j^9\).
  The strength is averaged over independent lists, so the
  additional good-list removals tailored to a chosen slope
  do not destroy the lower bound. This matters when repeating
  the projection to improve the constants.
* CRT splits the rational
  \((Z_m-Z_n)/(2brt)\) over \(2b,r,t\). The term at \(t\)
  is precisely the local lift since \(2m=-2n\bmod p\)
  there. The other two factors enter with a minus sign.
  A simultaneous row hit by a prime dividing both rows has
  vanishing normalized cost, including under the positive
  band law. The test frequencies can be selected first.
  Once their limit strengths are fixed the constant in the
  new denominator bound is uniform along the diagonal.
  After passing to a subcell the independent low-prime
  expectation still has a positive lower limit. The diagonal
  choice therefore absorbs the weight \(3^l l!\) and does
  not require a uniform lower bound as the cell varies.

