# Review of the alternating row-polynomial inverse theorem

Verification worker, 30 December 2026, 15:52 UTC.
This covers squares-polynomial-rows, group, descent, fibres
and return, as requested by the simplification worker.
I found no logical gap.

## Approximate polynomials

* Multiplication by \(e(-P_n(m))\) on the support of \(F_n\)
  leaves the cyclic cube norm unchanged. A contributing cube
  lifts through its initial increments because the chosen prime
  modulus exceeds the largest total displacement by a fixed
  factor. Dropping the \(n\)-row mask and weights after taking
  absolute values gives the claimed uniform lower bound in
  \(n\)-average with the density loss \(N/L\) bounded below.
* After summing in \(n\), the coefficient estimates follow
  from [Green and Tao, Theorem 2.9](https://arxiv.org/pdf/0709.3562)
  on the circle. Passing from binomial coefficients to
  ordinary powers uses only fixed denominators, and a
  term of higher degree contributes an error no larger
  than the allowed error at any lower degree. The alternating
  sum of the rounded coefficients thus has boundedly many
  possibilities. The subtraction of top faces preserves the
  original subset, even though the base changes, and fixing
  that old base removes the \(O(N)\) ambiguity.
* The resulting exact cube count has precisely the required
  normalization for [Manners, Definitions 1.3.1–1.3.2 and
  Theorem 1.3.3](https://arxiv.org/pdf/1811.00718). An
  approximate polynomial on a subset of a prime cyclic group
  agrees on a positive proportion with a nil-polynomial of
  bounded complexity. [Appendix C of the same paper](https://arxiv.org/pdf/1811.00718#page=122)
  supplies the weighted-coordinate statements, including
  boundedly many possibilities for the integral presentation,
  the lift after pullback to integers and the word metric
  bound. The polynomial used in the final real evaluation
  can have arbitrarily large coefficients.

## Evaluation group and four-copy law

* The right substitution action satisfies
  \(\rho(g)\rho(h)P(X)=P(Xgh)\). Every term in a product
  coordinate beyond the left input carries positive weight
  in the right input. Thus \(\rho(g)-1\) lowers weighted
  degree. The lattice of polynomials integral on the group
  lattice is full by the weighted binomial basis, and the
  section evaluation is unchanged because the correction
  evaluates at \(\sigma(g\Gamma)^{-1}g\in\Gamma\).
* In the auxiliary polynomial-map group the brackets of
  two first-input pure vectors have the first-input type
  and stay in the allowed degree range by the filtration.
  The corresponding fact holds for the second input.
  Cross brackets and all subsequent mixed brackets lie in
  \(V\times V\). Evaluating a rational homogeneous basis
  in lattice coordinates gives polynomials with bounded
  denominators. After scaling by a sufficiently divisible
  integer all these evaluations lie in the lattice, and
  triangular reduction proves cocompactness. The initial
  change from \(u_N^0\) to a bounded representative on the
  right preserves every integral dilation in the quotient.
* A failure of divergence for a rational homogeneous
  horizontal functional fixes an integer on a subsequence
  by boundedness. The product with the small correction on
  the left and the rational correction on the right lies
  in the homogeneous kernel by the bracket hypothesis.
  The dimension therefore drops at every such step.
* The four-copy subgroup has independent pure Lie coordinates
  at the vertices and mixed Lie coordinates at the edges.
  If a nonzero horizontal functional on this subgroup had a
  bounded smoothness norm on boxes, a top nonvanishing
  coefficient would give a homogeneous rational functional
  killing brackets on a copy of \(K\). The embedding that
  duplicates the pure coordinates at the incident edges is
  a homomorphism because its other entries are projections
  to the pure quotients. Restriction to one bidegree still
  kills brackets. The progression substitution only multiplies
  this top coefficient by the fixed step power, then a fixed
  factorial in binomial coordinates. This contradicts the
  escape condition.

* Consequently the [corrected multiparameter quantitative
  Leibman theorem](https://arxiv.org/pdf/1311.6170#page=3)
  applies. Its short-side exception cannot occur since
  each interval used has length comparable to \(N\).
  Disintegration of Haar law in the four-copy group gives
  independent Haar laws on the four mixed fibres. The
  projections of the chosen lattice are the pure lattices
  and its intersection with the mixed subgroup is the
  product of the mixed lattices, as required here.

## Returning from the nilmanifold

On a fixed compact chart the right lattice changes can
indeed be fixed for late \(N\), by shrinking within a finite
cover before restricting the row data. The insertion of a
mixed group coordinate changes the polynomial coordinates by
\(\rho(g_i b_i^{-1})W_i\). Evaluating at
\(\sigma(g_i\Gamma)^{-1}=\gamma_i^{-1}g_i^{-1}\) gives the
fixed character displayed in the draft. When it is nontrivial,
the four-copy integral vanishes independently of arbitrary
further row masks, using the cut norm on the full grid.
When it is trivial, partitioning both pure coordinates of
each row gives the desired comparison with the diagonal.
For the reciprocal application, the Taylor remainder is
\(O_K(j^{-1})\) after multiplication by either numerator.
The congruence inverse truncates exactly since \(K\mid J_0\)
eventually. The symmetric polynomial replacements have
degree at most \(D\) in the opposite row separately, even
though the first-row multiplier may be unbounded there.

