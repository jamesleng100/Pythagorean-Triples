# Simultaneous escape with congruence-dependent profiles

Verification worker, 2026-12-30 08:33 UTC. The consolidated draft
exploration/simplification-dec30/squares-real-vector-profiles.tex has
SHA-256
ecd071c7c34fc4b4c32316a922b67d184718152d2435c5b0aaa937703651ab9a.
I found no gap, assuming the earlier large-prime input audited in #117.
The profile hypotheses permit subpolynomial moduli with arbitrarily
many prime divisors.

## Joint local comparison

Every $p_i$ on the productive event exceeds $X^\alpha$ and eventually
$q$, since $\sqrt X\le Y\le X$ and $q=X^{o(1)}$. The upper bound
$p_i\le X$ follows from the radius $1/2$ and the form bounds. Removing
fixed common divisors changes $W$ to a finite mass weight, which can
be renormalized at fixed cost. On any root lattice for $d_i$ the form
$Q_i$ and the polarization $Q_i(u+v)-Q_i(u)-Q_i(v)$ vanish modulo the
part $b_i$ of $d_i$ above $q$. Hence the values of $Q_i/(e_i b_i)$
modulo $q$ are constant on each translate of $mq\Lambda$ in the fixed
class inside $\Lambda$. This works for arbitrary powers in $b_i$,
including powers above the exponent of that prime in $q$. The $q^2$
subtranslates have uniform weights and split by CRT.

At a prime $\ell\mid q$ outside $m$, the index cost $\ell^{-j}$
times normalized conditional Haar on a chosen root lattice of index
$\ell^j$ is ambient Haar restricted to that lattice. Keeping the three
unit quotients forces the exact valuation pattern, at most one positive
entry. This excludes nonprimitive points even for the all-zero pattern.
The two choices of root are disjoint on primitive pairs. Dropping upper
constraints on the cofactors and summing over all patterns therefore
gives Haar on primitive pairs. The sieve factors lost at divisors of
$q$ cost at most a constant times $\prod_i Z_i(q)$ by matching the
first-order terms, and the remaining insertion has bounded second moment.

For the conditional density bound one fixes $b_i$ alone. Each prime
outside $m$ gives uniform units for the $i$th norm after conditioning
on its own valuation. For a split form this follows from product
coordinates with determinant a unit. For the other primes the norm
comes from the unramified quadratic extension. At prescribed primes,
squares of the scaling units preserving the class have bounded index
depending only on the original modulus. Only this marginal is needed.

## Fourier concentration

Removing the primes of $q$ in the hyperbola estimate costs $X^{o(1)}$
in the error, since the inverse Euler factors have degree at most two.
In the Gram matrix of $\sqrt p(K_p-1/p)$ the off-diagonal entry is
$O(X^{-\xi/2+\theta+o(1)}/\sqrt{pp'})$. Summing in $p'$ still saves a
power. The shift of the logarithmic cutoffs by $\log p$ introduces
errors with bounded squared sum under $1/p$.

For the large $t$ test I checked the derivative estimate against the
[first page of Elkies's notes](https://people.math.harvard.edu/~elkies/M259.02/vdc.pdf).
At $H=R/(bq)$ the $k$th derivative is comparable in absolute value to
$|jt|H^{-k}$. The chosen order lies in a fixed finite set for fixed
$A,\beta$. The second term divided by $H$ has exponent at most
$-2^{2-k}+(7/4)/(2^k-2)<0$. The residue sum is harmless because
$qH=R/b$ and the sum of reciprocal least common multiples is
polylogarithmic. The leading bound is absolute, essential for choosing
$\beta$ small after the allowed pretentious error. Once $|t|<1$ and
the character order is bounded, the final integral test uses the
ordinary prime number theorem on fixed progressions and partial
summation over a fixed logarithmic ratio. The conclusion $|t|\ll 1/T$
follows. Hyperbola cancellation for a quotient of distinct characters
works except when twisting by $\psi_i$ makes it principal. There is
at most one such partner per row. The bounded net and the Gram estimate
therefore bound the number of large characters independently of $q$.

## Restoring all primes

The difference powers of $E$ cover its period circle after boundedly
many steps by Fourier decay in the convolution exponent. Compactness
gives actual representations. The period is itself a difference.
Extensions by these representations use bounded-length relations only.
Exact additivity into the finite character group forces triviality after
the common power $L$. After subtracting the real slope at $R$, the
remainder on the circle is bounded for each fixed $X$. Dividing
repeated sums by their length gives the uniform $O(1/T)$ error.

Although normalizing $w_i$ by the whole $b_i$ introduces unit factors
at other primes, their characters are multiplicative, so each correction
groups with the prime where the valuation was sampled. All character
factors become $L$th roots. Comparing independent local samples on the
all-zero and simple one-slot events removes them by taking the $L$th
power, giving all missing terms at $\ell\mid q$ with their reciprocal
weights. To integrate uniformly over varying $E$, for small arguments
discard $|u|<d/4$, and away from zero a sufficiently short arc about
the integers excludes less than $d/2$ of $[-R,R]$ after multiplication.
The clipped-square lower bound follows. A fixed initial prime set of
sufficient reciprocal mass bounds the slopes and common primes
$1\bmod8$ identify the limiting slopes.

## Reconstruction and profile tests

The transform of $F(v-\log n,wn^{-1})$ contributes
$e(-t\log n)\overline{\chi(n)}$. The retained set has measure
$O_\eta(1/T)$ in Lebesgue times counting measure. The $L^2$ error turns
into averaged absolute error at the translated arguments by the
one-coordinate marginal above. Successive cutoffs allow earlier
projections to be bounded by constants depending on their own cutoffs.
On the projected product the three restricted Fourier $L^1$ norms are
bounded, so averaging over local parameters before absolute values
leaves exactly the recovered supremum.

For polynomials the only kernel is the common constant by strict
convexity of $a\log a+(2-a)\log(2-a)$ and the highest two radial
coefficients. The compact derivative argument therefore applies.
The lattice comparison costs $X^\kappa$ for that many pieces per
residue since along a line only the combined breakpoints matter.
The worst lattice error saves $X^{\delta/4-3\sigma-o(1)}$. For deletion
of high derivatives take a sufficiently large fixed exponent before
summing over $X^{3\kappa}$ combinations.

For the monotone case one may choose auxiliary primes, patches and
angular separation before the final mesh. The diagonal-line volume
bound is four times the largest conditional atom. The rounded midpoint
stays strictly between the witnessed arguments in each slot by the
separation and oscillation bounds, so piece endpoints introduce no new
choices. For a fixed patch and prime pair the step function has $O(T)$
pieces. The bounded difference from angular separation is a one-slot
concentration event with a centre depending on another cofactor and
the logarithmic scale, exactly the uniformity from the Gaussian argument.

## Endpoint-only variant at 08:34 UTC

I also checked the replacement draft
exploration/simplification-dec30/squares-real-vector-endpoint-profiles.tex
with digest ddcff4a6ce828617b04afc7e9989465332096769ed842395444dc1fc3d86a9de.
The change to four endpoint slots permits the profiles to be specified
only on $S\cap(\sqrt X,X]$. I found no gap in these changes.

* In the large-factor argument of #117, the balanced generators in the
  real quadratic ring have precisely the norm and inverse bounds needed
  to keep $|w|\ll\sqrt K$ on the support. Restrict the compact generator
  majorant to the invertible locus. Multiplication by a unit acts
  transitively on the complement of the two norm lines. A nonzero
  nonunit maps onto one of these lines with kernel the other, and both
  are disjoint projectively from the two test lines. The shortest lengths
  on the norm lines are $\gg\sqrt p$ since the nonzero integral vectors
  have nonzero integral norms bounded by a constant times their length
  squared. All variance and multiplicity estimates therefore continue
  to hold. In the strip the test primes exceed the fixed multiple of
  $K$ controlling $|A(w)|$, and the prime generator sieve has the same
  dimension and first-order Lebesgue cost as before. A single additional
  mean gain $c_0$ suffices after taking $\beta<c_0/2$.
* For a fixed finite list of distinct Gaussian prime norms, the
  divisibility insertion has variance at most $1/H+o(1)$ on the
  unconditioned disk. The pair measure $d\lambda/(TY)$ times counting
  in $w$ has bounded mass on the union of supports independent of the
  list, so the displayed Cauchy–Schwarz estimate follows. In a fixed
  off-diagonal pair, the middle terms differ by a constant, and
  primitivity of either input implies primitivity of $w$. Since
  $(1-\delta)(1/2+\delta)>1/2$ the four large primes exceed $\sqrt X$.
  Their cofactor product is at most $Y^{1-2\delta}$. Enlarging the
  fixed prime set in the off-diagonal upper bound does not affect the
  previously chosen lower bound. The eight split lines are disjoint
  outside that enlargement and give sieve dimension four.
* The two rotations differ by an angle outside $(\pi/4)\mathbb Z$,
  since their Gaussian norm ratio is neither a rational square nor
  twice one. Thus $1,a,a'$ are independent on every open interval.
  The space of constant tuples annihilated by the four angular weights
  is generated by $(1,1,1,1)$. For the next radial coefficient in the
  polynomial argument the singular term at a nearest endpoint has
  form $c x^2\log |x|$ plus a function with bounded second derivative,
  where $c\ne0$. The other rotation has no endpoint there. This rules
  out any linear relation with the angular basis. For monotone profiles,
  the determinant for three angles is nonzero almost everywhere.
  The expected common probability is at least $d^3$, while the
  diagonal-line bound in four dimensions is at most eight times the
  largest atom. The three bounded angular expressions therefore bound
  all four middle values modulo a common constant. The one-slot
  concentration bound gives the contradiction.

