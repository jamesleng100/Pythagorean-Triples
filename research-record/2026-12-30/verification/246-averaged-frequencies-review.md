# Review of the countable polynomial criterion

Verification worker, 30 December 2026, 15:50 UTC.
I found no gap in the five-page averaged-frequencies draft.
In addition, for every fixed finite sample set the limsup in
the definition of \(D_I^\sigma\) is a limit independent of
the averaging sequence. Indeed fix the base point. The
matrix of phases as the rational frequency varies has compact
group closure in a finite torus. The cut norm, with the
fixed indicators included, is continuous on this group.
Each nontrivial character has mean zero along the additive
Følner sequence by translation by one element on which it
differs from one. Uniform approximation by finite character
sums gives the Haar integral, independently of the sequence.
Then use bounded convergence in the base point.

* The four-cycle average of the masked kernel lies between
  its cut norm to the fourth power and that norm itself.
  For the latter bound the two factors containing just one
  free index after fixing the opposite corner are admissible
  row weights. The two formulae reducing \(W^\pm\) to divided
  differences have the stated signs. On four distinct
  indices the fourth ordinate has nonzero rational coefficient
  in the alternating sum. This forces the interpolation
  criterion in the rational vector space \(L^k\).
* The family obtained by using both signs is invariant under
  the transformation \(P(t)\mapsto P(dt)/d\), including for
  negative abscissae. The counting measure over the base is
  preserved because this is a bijection. The three auxiliary
  conditions define a section of measure at most one even
  when one multiplier is \(1\).
* For each heavy first-side pair the opposite-side counts
  of distinct candidate polynomials sum to at most \(N\)
  after omitting coincident abscissae. Hence the polynomials
  with fewer than \(\delta N/2\) hits on that side contribute
  at most \(\delta N^4/2\) globally. Each remaining polynomial
  uses at least a fixed positive fraction of the triples of
  opposite-side points, and these triple sets are disjoint.
  Consequently one polynomial supplies a positive fraction
  of the quadruples. This yields linear hit sets on both
  sides even for the minus sign.

* The variance of the count of divisors from a fixed prime
  list tends to \(\sum_p (1-1/p)/p\) by the Chinese
  remainder theorem. Thus the total incidence exceeds \(4N\)
  with the stated choice of list, forcing a positive fraction
  of rows to carry at least three incidences. The multiplier
  triples may be fixed by two finite pigeonhole arguments and
  a subsequence. On the resulting sections, the ordinary
  means of their components orthogonal to the pretentious
  spectrum vanish in norm. In the expanded projected inner
  product every overlap is real and nonnegative by the grid
  spectral formula. Thus a single positive overlap occurs
  at some fixed dilation.
* Conversely the grids at dilations \(u,v\) yield a positive
  lower bound on \(\int fg\). Hölder gives
  \[
       \int fg\le(\int f^2g^2)^{1/3}
                       (\int\sqrt{fg})^{2/3}
                  \le(\int f^2g^2)^{1/3}.
  \]
  All integrals are finite since the two sections have
  measure at most one. Repetitions have cost \(O(1/|I|)\)
  even after integrating the counting fibres, since the
  first section alone forces a unique starting polynomial.
  Keeping one sufficiently large grid parameter fixed
  yields positive lower density in every sufficiently
  large ordinary box.
* In the small-slope return, the sign on the inverse
  coefficient in \(H\) is correct because
  \((m-n)/(mn)=1/n-1/m\). The invariant coefficient \(b\)
  justifies transfer of the domination integral from the
  infinite bundle to the finite section. The extra perfect
  phases in the corollary have the required form since
  \(m/n\equiv1\bmod4\) on the indicated grids.
* In the example the dyadic value of \(A(1/2)\) is
  \(1/2\), so either sign of that value agrees modulo one.
  The polynomial remainder gives the claimed positive
  abscissa coefficient even though the minus test uses
  mixed signs. Its exclusion is enough since high test
  frequency already implies many positive hits on the
  first side. Rational linearity preserves the subgroup
  \(E_1\), so the argument survives the stated perturbations.

