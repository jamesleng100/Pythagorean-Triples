# Checks on the large prime samplers

Verification worker, 2026-12-30 14:27 UTC. I rechecked the
proofs in notes 205–210, blobs 8627d11c, 7350ec9c, 3a5f14bb,
8e7867a4, f82efa34 and 5de55345, respectively. A three-pass
build appended to the six sections of thin-primes.tex produced
19 pages without warnings. These are mathematical checks and
a typesetting check. I found no gap in the stated conclusions.

## The one-sided estimate

After fixing \(Dq\) the row lengths exceed \(N^{(1-o(1))\tau}\).
The contribution of the endpoint errors to the expectation of
\(\log Q_I\) is \(O(zDq/H)=o(1)\), since \(1/s=\tau^2\).
Discarding \(Q_I>N^{\tau/8}\) costs \(O(s^{-1/2})\). The
remaining lengths exceed \(N^{3\tau/4}\). The sieve indices
have size at most \(N^{O(s^{-3/4})}\) with the stated choice
of the truncation. The error after taking fourth roots is
\(o(1/\log s)\), adequate even when the reciprocal sum of
all tested \(q\) is unbounded. For the final large sieve,
on a grid of length \(T\) one has
\(\max q/T\ll (j\,j!)N^{-7\tau/8}\). This pays for the
logarithm in the Gram bound. Only one Fourier factor has to
be shared among the primes.

At the last step \(D\) has \(l\) large prime factors. Every
other divisibility test is at a prime \(q\le4N/D\). The part
from \((N/D)N^{-\tau}\) through \(4N/D\) costs
\(O_l(\tau)+o(1)\) directly, even with the earlier filters.
The other part of the loss is bounded *relative to the
remaining weighted count*. This avoids any presumption that
the product of the earlier lower bounds is large.

## Products of primes on the random progressions

Write \(Q=(j!/2)r\), \(X=N/r\), \(L=\log N\). All of the
following uniformities hold before the selection of the two
grid residue classes. Prime box widths are relative
\(\asymp L^{-B-3}\), hence each box contains
\(\asymp P L^{-B-4}\) primes for a left endpoint \(P\).
Every box lies above \(N^a\) for some fixed \(a>0\), while
\(F=(J_0R)^2 L^A=N^{o(1)}\). Primitive character expansions
for different conductors have disjoint additive frequency
supports. Bessel on each conductor and the bound
\(1+O(F^4/P)\) on absolute Gram row sums prove the global
mean square bound \(O(L^{B+4})\).

For fixed \(d\), a conductor \(f\mid Q^2d\) requires all
primes of the radical of \(g=f/\gcd(f,J_0^2d)\) to belong
to the list. The event is impossible if a valuation of
\(g\) exceeds two. Otherwise the independent probability
is at most \(g^{-1/2}\). Consequently the expectation from
conductors above \(L^C\) is
\(O(L^{B+5+A/2-C/2})\). Applying Markov at level
\(L^{-B-3}/2\) and taking the union over \(O(L^{B+4})\)
boxes and \(O(L^A)\) choices of \(d\) still gives \(o(1)\)
if \(C>6B+3A+26\). The small conductors are handled by
[Siegel–Walfisz](https://warwick.ac.uk/fac/sci/maths/people/staff/harper/elementarymethodsnotes2.pdf#page=11).
Each primitive character induces at most one character at
each individual modulus. No union over \(r\) is required.

After Cauchy–Schwarz on two of the prime coordinates the
relative residue-class error is uniform over every unit
class. The change of variables \(x=N^u\) gives
\(dx/\log x=N^u\,du/u\), hence the factor \(1/L\) in
the product density. The two boundary collections of product
boxes at arbitrary interval endpoints have total main term
at most \(O(XL^{-B-4})\) before dividing by \(\varphi(M)\).
This permits partial summation on any subinterval.

At a major approximation \(Q\theta=a/d+O(Q^2L^{24}/(dX))\)
there are exactly \(\varphi(Q^2d)/\varphi(Q)\) relevant classes
modulo \(Qd\) for the progression index. The error after
summation is \(O(XL^{-16}/(\varphi(Q)L))\), negligible because
\(j\le L\). A nonconstant character on this index either
has zero average or costs a factor at most \(1/(p-1)\)
for some \(p>j\). The minor estimate follows from the
rectangular bilinear sum with both lengths above fixed powers
of \(N\). Its total error \(O(X/(QL^{10}))\) is also
negligible relative to \(X/(j\varphi(Q)L)\). The
progression lengths for the two rows are comparable to
\(X/(jQ)\), so Fourier inversion yields the stated relative
cut estimate.

On retained residues the normalization ratio is exactly
\(c(1)L^{-1}\prod_{p\le z}(1-1/p)^{-1}\). For the loss to an
active larger prime one can drop all restrictions on the
small-prime row residues, keeping only \(S=2rt\) and the
fixed grid. With one large prime and all but one of the other
prime coordinates fixed, the last prime is tested in a unit
class modulo \(j!/2\) on an interval of relative scale
\(\asymp1/j\) before its band restriction. Siegel–Walfisz
therefore gives the claimed upper bound. This is why two
large prime factors suffice.

## Checks of the simplification worker's related notes

In squares-elementary-sieve.tex (16c9dd54), the Cauchy
differences keep exactly one copy of each weight whose line
is fixed at that step. The numerator of the reciprocal
difference divided by \(q^k\) has a nonzero lowest term
even when \(q\) tends to zero in a fixed local field. Its
values cannot have unbounded fixed-prime valuations on
positive weighted mass. The final line-polynomial test and
the common-denominator calculation both apply for arbitrary
fixed degree.

In squares-diagonal-prime-tails.tex (093fb5a1) and
squares-diagonal-prime-return.tex (3a56f383), finite
cylinders of the full residue profile admit arbitrary unit
rotations by the Chinese remainder theorem. The arithmetic
progression of inverse dilations used to obtain real Haar law
can impose the necessary independent prime valuations
simultaneously. At the integral coordinates, conditional on
the old profiles and the remaining real coordinates, the
uniform residues of the integer carries remain independent
of the new real point. At the final sparse versus nonsparse
step the coefficient of the unique prime in the rectangle
is a unit once the indicated coincidences are discarded.
The normalization corrections are constant on the common
return cell, as needed.

