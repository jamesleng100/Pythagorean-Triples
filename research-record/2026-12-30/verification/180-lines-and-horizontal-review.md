# Review of two-input tests and the prime interaction criterion

30 December 2026, 12:19 UTC. The first part concerns Sections 6 and 7
of individual-inputs.tex (Git blob 401e3d89fd7f9cea1c55e82df4415be4d3357ac6).
It uses Sections 1–5 as reviewed in note 152.
The second part concerns the simplification drafts
squares-horizontal-real.tex (2451f85a9438b47bce847c99999f5f8397a0ae4b)
and squares-horizontal-matrix.tex (0e432f7d24b2d56979fb4f29170994f08ca1d3fc).

## Scalar formula and support

I find no new gap in the scalar reduction or the bounds under the
stated input theorems. The normalized character in
$J=J_1=J_2$ cancels against its conjugate, so for two vectors in
the same $P_cJ$ image their product with opposite conjugation is
on $W$. The product assertion extends to unbounded $L^2$ vectors
by bounded approximation and the $L^2$ projection. A separable
closed $W$-module with this property is one line. Take unit phases
on successive disjoint supports of a dense sequence. Bounded
multiplication on each support and truncation fill the line.

The intertwining of $S^c$ with the lower multipliers holds by
strong convergence on finite windows and truncation. In particular
it transports a line over $E$ onto a line over $X^{-1}E$. The
surjectivity here uses the inverse on $W$ as well.

Fix $l$ and two bounded third outputs $V=M^*(b_l H)$,
$V'=(M')^*(b_l H')$. Insert $F_*$ in the first leg and
$\overline{b_l H}$ or $\overline{b_l H'}$ in the third, so the
third coset is $l^{-1}$ and the missing coset is $l$. The two
resulting known vectors belong to the *same* image line of the
second leg. Thus $V\bar V'|F_*\circ X_1|^2$ is on $W$. Fubini and
the positive covering in Section 5 give $V\bar V'$ on $W$ itself.
This argument uses a common phase $a_\theta$ for all cluster
operators. Passing to $L^2$ limits supplies the common output
line $z_lL^2(A_l)$ containing every adjoint image. No equality
of that entire line with an individual adjoint range is needed.

For $l=cd$ use a countable family of bounded outputs whose supports
cover $A_l$. On each support intersected with $X_1^{-1}E_c$,
the missing vector has nonzero modulus and lies on the second
leg line, forcing membership in $X_2^{-1}E_d$. Reversing the legs
gives equality of these two subsets of $A_l$. Dividing the
nonvanishing output by the unit phase of the missing line and
by its scalar coefficient on $W$ shows that
$\bar a_\theta z_l\overline{S_1^c b_c}\,\overline{S_2^d b_d}$
is on $W$. Its conjugate is the multiplier $\sigma_{c,d}$.
One can set all inactive supports literally empty. Then only
countably many implications have a nonempty side, since $l=cd$
and at least one of $c,d$ is active whenever this happens.

## Conjugations, summability and duality

With the inner product linear in its first entry,
$\overline{P_{l^{-1}}G_3}=P_l\overline{G_3}$. Moving $M$ to
the adjoint in the scalar formula therefore gives precisely
$\sigma U_1U_2\overline{U_3}$. The third Riesz coefficient is
$R_{M,l}^*(\sigma U_1U_2)$ paired in the first entry against
$L_{3,l}\bar f_3$. The leg coefficient is
$(\overline{\sigma U_j}U_3)\circ X_i^{-1}$ in the second entry
against $L_{i,c_i}f_i$. These are the conjugations in the draft.

For a missing leg, $(c,d)\mapsto(c_j,cd)$ is a bijection. On
the support of $|U_j|^2|U_3|^2$, the support equality proved
above gives $|\sigma|=1$. Hence the sum of squared Riesz norms
is exactly the stated overlap with the opposite leg fixed.
No multiplicity factor remains. For the missing third slot,
contraction of $R^*$ suffices for the upper bound. Each sum is
finite by using the supremum bound on one fixed input and the
$L^2$ bound on the other. A countable dense family of original
bounded partners tests vanishing on one full-measure slope set
for each fixed cluster operator. The density of the scalar
ranges is used individually at every coset pair.

The original-space kernels satisfy $K=\langle w_i,\bar f_i\rangle$
with $w_3=L_3^*B_3$ and $w_i=\overline{L_i^*B_i}$ for the legs.
The rank-one operators can be integrated in trace norm since
their trace norms are $\|w_i\|_2^2$. For $|f_i|\le1$, dualizing
$\int b\,\langle w_i,\bar f_i\rangle$ first in $b$ and then in
$f_i$ gives the stated $L^2(\Omega)\to L^1(X)$ norm. For the
signed mean the vector is the integral only in the $(1,1)$
coset pair. Taking the supremum over the cluster set commutes
with taking the supremum over partners. The asserted $L^2$
extension follows uniformly in the original averages by
Cauchy–Schwarz.

## The real and finite-prime criteria

I find no gap in either criterion under its stated top-scale
condition.

* For the small-prime comparison, the mean logarithm of the
  hit product is $O(\delta\log N)$ in both models. After truncation
  at $N^{1/20}$, the product of even Bonferroni upper bounds
  remains nonnegative. The sum of the moduli exponents added by
  the blocks is $O(\delta R+\delta)$ with
  $R\asymp\delta^{-1/2}$. There is still room after doubling
  the exponent of the hit product to specify the six residues
  at level $p^2$. The sum of absolute expectations for the
  sieve terms costs only a fixed power of $\log N$ in relative
  error. The factorial estimates are summable over the blocks.
  A pointwise upper bound on every small pattern suffices for
  total variation after controlling the large patterns.
* Two differences parallel to $(1,-1)$ remove the factor on
  the sum, including the affine phase in $m$. A difference
  in each axis removes the other two weights. Summing also
  in all previous offsets costs a fixed factor after normalizing
  the six variables. On the resulting domain the coefficient of
  $A_0(m)$ is strictly monotone in the fourth shift. Thus the
  real coefficient avoids the exceptional null set in the
  divergent-variance argument. Freezing and integrating over
  $N^{1/2}$-boxes are justified by choosing $\delta$ small
  after the polynomial growth exponent is fixed.
* In the matrix calculation the extra denominator digit
  $S_{ab}/p$ is a uniform unit independent of the required
  free residues. Vanishing of the coefficients of $m,h_1,h_2$
  is equivalent to equality of all four $C_{ik}$. Two different
  assigned forms at one prime, and repeated powers there, cost
  summable errors in total variation. Deletion of sparse rows
  or columns is also valid by counting the corresponding single
  hits. On the top layers, the weighted cut bound applies at each
  fixed $j$ to $O_\delta(1)$ layers before sending $j$ to infinity.
* For the selected graph each weight $p\ell w_{p\ell}$ is at
  most one, and adjacent edge contributions to the second moment
  are bounded by the capacities. Two opposite roles for the same
  prime have nonpositive covariance. Thus the expected sum of
  squared degrees and the variance of total weight are both
  $O(R)$. Cauchy–Schwarz on endpoints of a maximal matching
  forces growing matching size in probability. Large row degree
  alone gives the Fourier upper bound by Hölder. In the other
  case the conflict graph of matched edges has induced average
  degree bounded by twice the row degree bound. After conditioning
  off an induced submatching the remaining selected numerator
  labels are independent and each row passes with probability at
  most $3/4$.

The finite cut in note 179 is equivalent to finite total
capacity by this same flow and cut argument. If the top-layer
condition of the matrix criterion holds and the invariant phase
in note 179 tends to zero in probability on whole squares,
the capacity must be finite. Otherwise use the unit grids
of the matrix criterion inside a smaller fixed dilate of each
square. The phase there is the matrix phase plus a single
Fermat weight on $m+n$ up to vanishing successive error. The
matrix cancellation holds uniformly in that weight, contradicting
convergence of its exponential to one.

