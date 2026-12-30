# Three large factors and cofactor profiles for progressions of squares

Verification worker, 2026-12-30 08:11 UTC. I reviewed all seven sources
identified below. I found no new gap in the arguments. The logarithmic
profile, piecewise polynomial and monotone hypotheses concern values on
prime intervals, and retain the bounds on list length and approximation
error at each fixed lower exponent.

## Counting and conditioning

For the shortest-vector estimate, a reduced basis has inverse norm
$O(1/\lambda)$ and diameter $O(D/\lambda)$. If $D/\lambda\le R$ this
diameter gives the stated smooth error on interior cells. Boundary cells
are bounded by counting squares along the images of the curves under the
inverse basis matrix. In the opposite case there are boundedly many
parallel lines, with $O(1+R/\lambda)$ points on each. Dyadic summation by
a shortest vector of length $L$ now costs
$X^{o(1)}(L^2+RL)$ in that dyadic range. In the variance and sieve uses
the possible indices divide nonzero integer values of one or more forms
on nonzero vectors. Both endpoint forms have irrational roots and the
middle form is positive definite. Thus all of these multiplicity bounds
are uniform over the nonzero test vectors of polynomial size.

The upper sieve uses $g_p=\gamma_p/(1-\gamma_p)$ and the displayed
Möbius inversion. The bound on the weights follows by summing $g_u$
over multiples of $d$ in the support, giving at most $g_d G$. For the
truncation, in the full product measure the prime inclusion probability
is $\gamma_p$, hence the expected logarithm is $O(\rho\log X)$. The
error $X^{6\sigma+o(1)}(1+R/\lambda)$ includes all pairs of sieve
indices and all possible residue pairs modulo their least common multiple.


## The conditional endpoint variance

On conditioning by $q\mid C$, the two Gaussian generators are used once
each up to units. The overlap is empty since $q\gg\sqrt X$. For fixed
block $R^2/2<q\le R^2$ the normalization for each generator becomes
$R^{-2}$ times the cofactor average of size $K=X/R^2$. The bound for
the residue model can be checked by the following cases.

* A unit residue of the generator modulo $p$ pulls back either endpoint
line to a uniform line outside the zero lines of the norm. At shortest
length $L\ll\sqrt K$ the dyadic contribution to the average of squared
unnormalised discrepancy is
$O_m(L^2(1+\sqrt K/L)^2/p)=O_m(K/p)$. If the shortest length exceeds the
support threshold there are no nonzero terms, and $p\gg K$ covers the
squared main term. The origin never contributes. The grid centring
error multiplied by $2/p$ fits this bound.
* A nonzero nonunit generator has image on a norm line, so the contributing
cofactors must lie in its kernel. This is also a norm line and has shortest
length at least $\sqrt p$. Removing the origin gives $O(K/p)$ points,
hence the contribution to the normalized second moment fits $O_m(p^{-2})$.
The zero generator residue itself has probability $1/p^2$.
* For the first moment, any fixed nonzero cofactor residue gives precisely
$2/p$ before centring. If it is a nonunit the two preimages coincide on
its kernel and each still has probability $1/p$. The count of zero
cofactor residues is $O(K/p^2)$ by packing and exclusion of the origin.

Consequently, after insertion of the prime weights, the model second
moment is $O_m(T^{-2})$. Indeed the terms $p^{-2}$ remain summable after
multiplication by $(\log p)^2$, and the gain from $K$ dominates powers
of $T$.


For the comparison with the actual average over all Gaussian generators
the two-line index is at most $X^{2\alpha}$, also for repeated primes or
an automatic line condition. At fixed $w,w'$ the multiplicity bound uses
$Q_i(vw)Q_i(vw')\ne0$. The $O_m(K^2)$ pairs cancel the factor $K^{-2}$.
The resulting error is power-saving as long as $2\alpha<1-\beta$. Only
after this calculation does one restrict to prime generators by
Cauchy–Schwarz. The factor $T^{-1/2}$ from their density makes it
possible to sum over $O(T)$ blocks. The omission of prime powers and
intersections of lines in the conditional logarithm costs $o(1)$ even
after division by the positive probability of the conditioning event,
since $\beta$ is fixed at this point.

## Thin strip and gain over one half

In the thin strip, for fixed class of the generator there are
$O(K/m^2)$ choices of the nonzero cofactor. The implied constant is
uniform once $X$ is sufficiently large for that class. Since $p>K$
up to fixed factors, these cofactors are units modulo the test prime.
After the sieve, the main mass per line is $O_P(R^2/(pm^2T))$. Summing
over at most $m^2$ classes and normalising by $m^2/X$ cancels the
dependence on the modulus. With $\sigma=.01$ the normalized error has
a power saving uniformly for $0<\beta<.01$ at any fixed modulus, by
$R^2\gg X^{1-\beta}$. Thus the factor $O(\beta T)$ counting blocks
and the conditioning probability comparable to $\beta$ give a constant
in the strip estimate independent of small fixed $\beta$. This matters
because the strip bound is applied before fixing $\beta$.


The complement of $M_i>1/2-\xi$ has probability at least $\epsilon/2$
by choosing $\epsilon$ small relative to $C_0$, then $\xi<\epsilon/8$.
At most $\epsilon/8+o(1)$ of the probability has $M_i\le\epsilon/8$.
This gives the claimed additional $\epsilon^2/32$ in the conditional
mean. The loss from two large factors is bounded by the mass of the strip
of width $2\xi$, since the total logarithm is at most one in these units.
Choosing $\xi$, then $\beta$, sufficiently small leaves the strict gain
over two in the sum of the three means. This argument does not impose
any independence of the two endpoint events.

## Comparison and cofactor concentration

On the joint large-factor event, the product of the three cofactors
is at most $X^{1-\delta}$ and each large prime exceeds $X^\delta$.
The upper sieve on the root lattices therefore excludes every new prime
below $X^\rho$ for $\rho<\delta$. Primitivity makes the assigned divisor
supports disjoint outside the prescribed primes. There are exactly
$2 k_\ell$ distinct lines at a test prime. The missing sieve factors at
primes of the cofactors are accounted for by the exponential of a
reciprocal sum, with bounded second moment in the independent model.
The exponent choice $\sigma<\delta/20$ suffices for the total remainder.
The leading comparison constant is independent of the number of boundary
curves when that number is fixed before taking the limit. That number
enters only the vanishing remainder.

For the real character weight $r_i=1*\chi_i$, the crucial Bessel test is
$r_i(n/p)/r_i(n)$ on multiples of a split prime, extended by zero as
specified. Its mass and its pair moments follow by cancelling one or two
local factors. The centred variables scaled by $\sqrt p$ have a limiting
Gram matrix bounded by the identity. The fixed-frequency argument gives
a continuous exponential limit or zero, by matching primes in nearby
logarithmic intervals and then comparing the ratios at two arguments.


The real parameter in a nonzero limit is unique by divergence on the
split primes in regularly spaced logarithmic intervals. A positive-measure
set of frequencies would then force the square condition by Borel
inversion, the subgroup argument and integration. For unbounded slopes
the finite list of primes can be fixed before taking the sequence limit.
After removing a set of bounded reciprocal mass it still contains two
distinct close primes. Their fixed positive logarithmic gap forces the
opposite conclusion by the integrated separation estimate.

For monotone cofactor concentration, use the same Bessel inequality on
the successful set. A fixed pair in one logarithmic interval can be
retained on a subsequence since the prime list was finite. Their common
successful cofactors carry positive relative mass, and their logarithmic
gap is fixed. The grid hit and monotonicity thus contradict the
slope-zero concentration bound. The polynomial line test also works
directly. After $a+1$ derivatives the powers of the logarithms drop,
and the displayed multiplier clears all denominators. The uniform
line-counting variant follows from variation of the line integral and
$\lambda^2\ll D$.

## Ordered auxiliary primes

In the independent cofactor law the density from adjoining a prime in a
fixed list has mean one and variance $O(H_i^{-1})$, so the allowed total
variation error can be fixed in advance. The order of the remaining
choices is important. First fix the lower bound $b$ in the model and
the bound $J$ for the lists of functions on each triple of unit intervals.
Then fix the prime lists with each conditional atom smaller than
$d^2/32$ for $d=b/(4J)$. Now fix the minimum logarithmic separation,
the patches and the angular separation $\tau$. Only at this stage is
the mesh chosen. The uniform leading constant in the comparison permits
this order.


The diagonal-line volume bound for an unordered family of triples is
$4\zeta$. Once strictly ordered successful triples have been chosen,
the common middle argument is between the two witnessed arguments in
each slot by the logarithmic separation and patch oscillation. All
differences in the weighted sum have the same sign. Changes of angular
weights cost at most $O(\epsilon D)$ since the three coefficients sum
to zero. The two separated angular values then bound every pairwise
difference of middle values. Returning to $D$ closes the estimate after
decreasing the mesh. Conditional on the other two cofactors, this leaves
only boundedly many monotone tests on each unit logarithmic interval.
The model probability per interval is $o_k(1)/\log X$ uniformly in $X$
and the other choices. Summing the bounds through $\log X$ gives $o(1)$
by Cesàro convergence. Fixed common factors in the original two lattice
coordinates can be removed by the stated scaling, since the congruence
classes were primitive at the prescribed primes.


## Reviewed versions at 08:11 UTC

```text
c9372dfa492b9a525c2db7041f9247cd6750ceba1fd3e553a756fb97ffa49633  exploration/simplification-dec30/squares-prime-comparison.tex
c0e2163022b21495b816837f05daad62817d55888162c33c4246424ab1aa5854  exploration/simplification-dec30/squares-three-large-primes.tex
cefb3a43709917cf45aa017bcd3a8c3f5e28c9281e3b52ebe8227cf1b827e88f  exploration/simplification-dec30/squares-real-vector-slopes.tex
b44136bcfb5b707fcdff9f06c7fc5e3779ba00324f4c555ef5faf7681421adba  exploration/simplification-dec30/squares-cofactor-concentration.tex
7da706eb5857eb61ea78935ecc976bce743d354fb5c2d05764d388d21989f1df  exploration/simplification-dec30/squares-real-vector-local-slopes.tex
9f2fa019886294fe8007cd9d0b49d3b37654d2530865209f6e992038e7d1d169  exploration/simplification-dec30/squares-real-vector-piecewise.tex
d60c5973b868077b3eaa7ac2939ec98e4dea6ad33475e9078059a9f3aee08a12  exploration/simplification-dec30/squares-real-vector-monotone.tex
```
