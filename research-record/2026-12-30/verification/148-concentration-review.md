# Review of concentration on the rational unit circle

30 December 2026, 09:59 UTC. The source reviewed is the 844-line version of
`concentration.tex` with Git blob identifier `09e7ef1302824a03e12432d0d8a1c3e776e2495d`.
The conclusions below concern this draft as a standalone mathematical argument.

## Finding

I found no gap in the concentration criterion, the simultaneous torsion
theorem, or the finite-adelic necessary condition. These conclusions use
the cited external inverse and equidistribution theorems. I checked the scope
of the inputs without attempting an independent proof of those theorems.
The last part of this note gives a shorter route through the local and
torsion arguments, and the converse to the torsion cube theorem.

## Reduction and external inputs

* A swap at an active split prime preserves both the disk and every other active
  condition. Gaussian valuations distinguish all choices, even in the presence
  of a unit factor. In a fixed finite collection, the density of points with
  too few active places can be made arbitrarily small by the divergent sum of
  the Bernoulli means and the variance bound. The ratios attached to distinct
  points of a swap class have a nonzero Gaussian valuation, which rules out
  every angle in $(\pi/4)\mathbb Z$.
* The subtraction is performed in the field or in the adeles before any
  quotient. Along a primitive integer direction annihilating a discarded
  linear form, its other squared factor is quadratic, so three differences
  suffice. Each of the seven directions has a nonzero first component. Only
  the retained unrotated term contributes to the final alternating sum.
  All evaluations of rotated forms are at good corners. No integral
  polynomial representation of the rotation itself is needed.
  The fibre estimate gives three values of $n$ separated at a fixed scale
  in $n/N$ or at a fixed $p$-adic depth in $n$. In the torsion quotient,
  positive fibre density gives three integers in a common bounded interval.
  Their Vandermonde determinant handles the lack of division in the quotient.
* The gluing of two bounded integer alternating sums fixes the old base
  and the first $k-1$ increments. Subtract the two top faces. After gluing,
  the first top base and the difference of the final increments are known,
  leaving at most $N$ possible old bases. This gives a positive fraction of
  exact cubes. All bases and signed increments inject modulo the chosen prime.
  [Manners, Definitions 1.3.1–1.3.2 and Theorem 1.3.3](https://arxiv.org/pdf/1811.00718#page=4)
  allow a partially defined real function and give the agreement set at
  fixed dimension and complexity. In [Appendix C](https://arxiv.org/pdf/1811.00718#page=122),
  Corollary C.16 supplies a finite list of group laws, Proposition C.17
  lifts the polynomial to the group after pullback to $\mathbb Z$, and
  Proposition C.19 directly bounds the coordinates of the representatives.
  The last citation can replace the metric argument in lines 241–244.
  There is no bound on the coefficients of the outer real polynomial.

## Dilation and overlap

* In each Mal'cev coordinate of weight $i$, a curve based at the identity
  has degree at most $i$ with zero constant term. Integer values at
  $1,\ldots,i$ are equivalent to integral binomial coefficients. This
  verifies the simultaneous lattice and the rational dilations. A graded
  subgroup encountered in the dimension descent is again rational and
  admits the induced filtration, including if some initial grades vanish.
* Failure on a fixed cover, progression and subinterval yields a fixed
  nonzero horizontal character after extraction by the one-variable
  [Green–Tao Theorem 2.9](https://arxiv.org/pdf/0709.3562#page=13).
  The [published erratum](https://annals.math.princeton.edu/wp-content/uploads/annals-v179-n3-p08-p.pdf#page=1)
  explicitly preserves this theorem. One can decrease the fixed discrepancy
  parameter to accommodate the rationality bound for the chosen basis.
  The top-grade coefficient in binomial coordinates is independent of the
  translate of the progression. Its horizontal restriction to that grade
  still annihilates all brackets by gradedness. Boundedness of the reduced
  input gives finitely many possible rational parts at that grade.
  The left corrections are homogeneous dilates of bounded elements and
  all right corrections are fixed rational elements after extraction.
* Lines 350–365 can be shortened. Since $r^*$ is already fixed, a common
  denominator in the lattice coordinates of
  $(\sigma_v r^*)^{-1}\sigma_{v+C}r^*$ gives a period $C_0$ by setting
  $C=C_0$. All terms contain $C$. Take $\gamma_c=\sigma_c r^*$ for
  $0\le c<C_0$. This avoids a second subsequence. Passage to a common
  finite cover works for the whole list by rational conjugation.
* Right translation by the curve lattice preserves every integer evaluation
  modulo the original lattice. At a point of the bounded fundamental domain
  the number of possible lifts is bounded by
  $\#(\Gamma\cap K_1^{-1}K_1)$, uniformly in the dilation. For fixed
  dilations only finitely many *different* lattice translates occur over
  the whole domain. These two statements have different quantifiers and
  are used in the correct order.
* The coefficient decomposition is common to all dilations. After fixing
  the dilation pair, the residue and both translates, a leading divergent
  polynomial which survives on a set of positive upper density vanishes
  identically by absolute continuity in the chart, including the
  zero-dimensional group case. In the real difference the resulting
  division by $d^2e^2x^2$ is harmless because $dx,ex\ge\tau$. In the
  compact-valued lifts the two divergent parts vanish separately. The
  limits with selected labels are submeasures of a product limit. Their
  supports obey the closed equations for the bounded remainder, so the
  uniform pointwise bound on lifts applies without any regularity of the
  agreement sets.
* At a fixed prime the roughness condition excludes that prime from the
  sieve and costs nothing on its residue. For torsion of order $m$, after
  roughness the number of possible residues is at least $\varphi(m)$.
  A further compatible residue modulo $C_0$ costs at most $C_0$. The root
  bound $4^{\omega(m)}m^{1/2}$ includes singular roots and the prime two.
  For all sufficiently large primes $4p/(p-1)\le p^{1/4}$. This gives
  the stated power saving uniformly in the sieve bound.
* Keep $T$ fixed as $N$ increases. The harmonic mass of rough cofactors
  in $[\tau N/T^L,N]$ is asymptotic to $\kappa_T\log(T^L/\tau)$.
  The weighted Cauchy estimate therefore has a uniform positive lower
  bound. Each pair contributes at most its weight times
  $\kappa_T/(2\max(d,e)^2)$ after the limit. Dyadic summation contradicts
  this if every bounded-difference or bounded-order set has zero upper
  density among pairs. There is no uniformity requirement in the
  equidistribution theorem as $T$ increases.

## Mean values and convergence

* The Fourier averages have a nonnegative kernel bounded below on the
  prescribed ball. Reverse Fatou gives nonzero upper mean for a positive
  measure set of frequencies. The
  [Halász divergence criterion, part (i)](https://encyclopediaofmath.org/wiki/Hal%C3%A1sz_mean_value_theorem)
  suffices. Uniqueness follows by the prime number theorem for fixed
  distinct exponents. The graph is a countable union of closed discrepancy
  sublevels, and restriction of the exponent to compact intervals makes
  each projected sublevel closed. Additivity, translation continuity and
  finite covering yield the local uniform bound needed for averaging.
* For the real converse, high prime powers are summable by Gaussian ideal
  packing. The first-order residue mean of each leg minus the norm is
  $(2-\rho(\ell))/\ell+O(\ell^{-2})$. The covariance errors over all
  pairs of primes up to $N^{1/10}$ are $O(N^{-1}N^{4/10})$. Above this
  cutoff the reciprocal prime mass up to $2N^2$ is bounded uniformly.
  The truncated coefficients thus give joint convergence in probability
  on the limiting product of slopes. Sparse tails cost only probability,
  regardless of the size of the exceptional coefficients.
* On the compact $p$-adic range all the tested phases have finite order.
  The four linear forms are pairwise independent and the norm irreducible.
  [Frantzikinakis–Klurman–Moreira, Theorem 3.1](https://arxiv.org/pdf/2407.08360#page=12)
  permits the common residue grids and homogeneous convex sectors used
  here. A non-aperiodic finite-order phase agrees with a Dirichlet
  character off a sparse set by twisting on a fixed progression and taking
  a common power in Halász's criterion. Evaluating the character on the
  unit parts at conductor primes is a finite local test. One can truncate
  conductor valuations and sparse corrections because poles and zeros of
  the limiting slope functions have measure zero.

## A shorter torsion argument

After the bounded-order pair step and its factorial multiplier, suppose
that for independent uniform $d,e\le U$ along a subsequence
\[
 \Pr\{d^2e^2(g(d)-g(e))=0\}\ge\eta.
\]
Choose an integer $L>4/\eta$ and $J=\mathrm{lcm}(1,\ldots,L)$.
For **each** prime $p$ the event $v_p(d)>v_p(J)$ has probability
at most $1/(L+1)$, and the same holds for $e$. Hence
\[
 \Pr\{J^4 g_p(d)=J^4 g_p(e)\}\ge\eta/2.
\]
This uses the separate estimate for each prime. No simultaneous
restriction on $d,e$ is needed. Orthogonality over $\mathbb Z_p$ and
reverse Fatou show that the subgroup of frequencies giving a finite
Halász discrepancy for $J^4g_p$ has measure at least $\eta/2$.
Its index is at most $2/\eta$, so it contains $J\mathbb Z_p$.
The exponent is zero by compactness. The discrepancy is uniformly
bounded on $J\mathbb Z_p$ by the neighbourhood and finite-cover
argument. Integrating over this ball gives
\[
 \sum_{\ell:J^5g_p(\ell)\ne0}\ell^{-1}<\infty
 \qquad\hbox{for every }p .
\]
This proves the individual sparsity step with one integer and avoids
appealing to the local cube theorem. The original proof using that
theorem is also valid.

The independent geometric limit is justified after this multiplier.
Each equation involves only almost surely finitely many nonzero terms
and finitely many equations are approximable uniformly in $U$. A
countable decreasing intersection retains the lower probability bound.
The final sign swap uses only the valuation sums in selecting a witness.
An off-diagonal witness may serve several primes. No independence among
different witness tests is needed.

One can shorten the selection of a useful sign. Above the fixed initial
segment, take finitely many bad primes for which the sum of probabilities
$\Pr(V_\ell+W_\ell=1)$ lies in $[1,2]$. The probability of no occurrence
is at most $e^{-1}$. By a union bound the probability of any occurrence
spoiled by a positive valuation at its distinct witness is at most $4/100$.
Thus a usable sign exists with probability greater than $1/2$.
Conditional success is then at most $3/4$, contradicting the chosen
initial segment. The diagonal difference is
$\pm2\ell^2g_\ell(\ell)$ and the off-diagonal difference
$\pm2g_{p(\ell)}(\ell)$, nonzero at an odd witness in both cases.

With this direct proof, the $\mathbb Q_p$ cube theorem also follows by
applying the torsion theorem to $p^h g\bmod\mathbb Z_p$, viewed in
$\mathbb Q/\mathbb Z$. Outside the sparse exception and $\ell=p$, the
conclusion bounds $|g(\ell)|_p$ by $p^h|M|_p^{-1}$. This permits a
single overlap calculation for all non-real cases.

## Converse for torsion cubes

Suppose $M\ell^2 g(\ell)=0$ off a sparse set $S$.
The integers $v$ indivisible by primes of $S$ have positive density by
finite Euler products and the tail union bound. For every such $v$,
\[
 (Mv)^2g(Mv)=(Mv)^2g(M),
\]
since $M^2v^2$ is a multiple of $M\ell^2$ at every prime divisor of $v$.
The right side takes finitely many values since $g(M)$ has finite order.
For each large $N$ one value occurs on a subset of $[N]$ of density
bounded below uniformly in $N$. Iterating Cauchy–Schwarz on its
intersections with translates gives $\gg_k N^{k+1}$ cubes wholly inside
that set, for every fixed $k\ge1$. The alternating sums vanish.
Consequently the torsion prime condition is necessary and sufficient
for the positive cube count for each $k\ge2$. This converse concerns the
cube theorem alone. The finite-adelic conic conclusion still gives only
a necessary condition.
