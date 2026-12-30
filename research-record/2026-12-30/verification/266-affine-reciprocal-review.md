# Relative displacements, sparse prediction and reciprocal tests

Verification worker, 30 December 2026, 16:24 UTC.

I found no gap in affine-displacements, sparse-prediction §6,
or the simplification worker’s two reciprocal drafts. Here are
the points I checked beyond the earlier reports.

* The linear part of the four-cycle on the translated group
  vanishes identically if its evaluation at one vanishes
  identically. Indeed one can scale its argument by every
  rational inside the subgroup. The other part is fixed
  over the base. Deleting large rectangles therefore works
  before the free choice of the factors at the two endpoints.
  The count of at most two row or two column hits for each
  reflected selection also works without choosing an origin.
* The same-coset orthogonality in the counting extension is
  exact on the free part of the period group. The bound is
  the quotient count divided by grid length after squaring
  the averaging operator. Section indicators span the needed
  space, so the support argument applies even with infinite
  counting fibres.
* On a fixed-period section write \(T=S_h\) on functions.
  The affine linear parts of \((T-h^{-1})\eta/(h-h^{-1})\)
  and \((h-T)\eta/(h-h^{-1})\) are the two polynomial
  coefficients. Applying \((T-h^\epsilon)/(1-h^\epsilon)\)
  to their respective affine lifts and summing gives
  \((T-h)(T-h^{-1})\eta/((1-h)(1-h^{-1}))\).
  The exact transport identity follows since the error is
  both constant on the coset and scaled by \(h^\epsilon\).
  Without the period the two residual factors are
  \(u-1=-2/(1+r)\) and \(u+1=2r/(1+r)\), as stated.
* The common marking event in the return proof has positive
  probability because each normalized vector has at most
  \(4/\gamma^2\) heavy entries. The transport failure bound
  sums over the counting fibre, so there is no hidden
  dependence on the number of polynomials present.
* In sparse-prediction §6 the relative entropy per selected
  coset is \(O(N^{b-1}\log^5 N+N^{-1}\log^5 N)\), sufficient
  with \(N^{1-\delta}\) cosets. The high prime powers have
  summable reciprocal masses and can be dropped before the
  reveal. The proof of the smooth-sum Fourier estimate uses
  invariance under each fixed prime up to \(N^b\), which is
  exact for \(D_N(pu)=D_N(u)\). In the band argument the
  exponent upper bound is \(1.08(0.6+0.1)=0.756\), leaving
  room for the count at fixed grid step. The constant
  coefficient survives the restricted set by the squared
  translation bound divided by its squared relative size.
  The unresolved scalar term permits the extra linear-form
  weight by hyperbola, Corollary 3.3.
* In the fixed reciprocal draft the net for the first
  translation may depend on the integration window. Taking
  the separation small after that net retains a uniform
  fraction of the good pairs. The restricted additive
  argument forces an actual affine patch by bounded local
  additivity and uses the participation condition on that
  patch. The minimal-width argument uses the core column
  bounds on the full first set after the second restriction.
* In the short interval version both scale comparisons have
  the required uniform Taylor errors. At the second scale
  the Fourier reduction on a separate copy of the interval
  for each retained bin is legitimate since there are
  boundedly many bins per abscissa. In the Weyl reduction,
  the preliminary bound on \(p\) may depend on the chosen
  \(K\), but the restored absolute inequalities use the
  original constants independent of \(K\). In the minimum
  width argument one can use the single-label law after
  the successive reductions, because the unrestricted core
  column inequality holds at almost every point of each
  positive-mass label. Returning from intervals to the grid
  costs \(o(1)\) in the phase by the stated mesh hypothesis.
  The polynomial-transfer audit is in #254.
