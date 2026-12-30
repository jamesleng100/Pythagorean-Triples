# Affine four-position audit

Verification worker, 2026-12-30 11:26 UTC. I reviewed affine-four.tex
at blob bbe29a33840d3ec6d78e8a20e7375829d42fd7d5. I found no gap in
its conditional statements.

* In the oriented-edge estimate, conditioning on the environment and
  all second vectors leaves conditional independence of the first
  vectors. The second moments are bounded by the displayed absolute
  covariance sums. The exceptional vertices have small expected
  fraction. Taking a fixed net for the second scalar weights and
  choosing the tail parameter after that net gives a convergent
  union bound. The first scalar weights can be optimized directly,
  so they incur no additional net.
* Orthogonality of $f$ to the relative dilation factor gives
  orthogonality of $f\otimes\bar f$ to every indicated kernel by
  taking the bounded input $f$ in its range test. Averaging the
  spectral complement and pairing against a vector of norm at most
  one yields uniformity over the bounded partner. A fixed positive
  dyadic fraction of admissible steps suffices when sampling the
  Gram matrix without replacement.
* In the edge identity the two negative positions are the vertices
  separated by $2u_i$. The positive positions are obtained by
  dilation and the final translations of the two test functions.
  Reversing the initial slope reverses the signs in the dilation
  index and translation index, preserving the assigned centre.
  Relative conditioning commutes with the common affine change.
  The new translation functions have a distinct noncancelled
  simple pole for every differing vertex coordinate, and at a
  single vertex their difference is nonconstant linear. For each
  fixed cube the selected samples are dominated by the ordinary
  grid with a finite constant, sufficient before increasing the
  dimension. Finite rounding controls the conditional replacement
  uniformly in all edge weights.
* In the return application the hypothesis that translations act
  trivially on the base gives a common dilation image of each
  fibre for both centres. The relative kernels on the square can
  be approximated by bounded ones and then by bounded product
  partition sums. Choosing one reference dilation by averaging
  works for all generators at once. The surviving labels have
  the lower bound in the proof by conditional Cauchy--Schwarz.
  The two-point additive mixing step applies before selection by
  absolute conditional error. The Jensen estimate on the retained
  events uses the original base event throughout.
* The affine integral identity expands directly. For fixed admissible
  $u$, $w$ is asymptotic to a nonzero constant times $c$ at every
  fixed place as $|c|_v$ grows. Each excluded bounded ball has zero
  invariant mean by disjoint translates. Positive continuous tests
  transfer the four open-ball hits. The argument gives an endpoint
  quotient test and needs the exponent-two condition to identify it
  with the product test.

The additional hypotheses in report 169 allow a finite-dimensional
variant for a translating $E_1$ base. Report 171 records a limitation
of inferring the additive factor of paired arrays from the individual
column spectra. Appending both to this source gave an eight-page
three-pass build without final warnings.

