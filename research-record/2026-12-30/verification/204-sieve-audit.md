# Audit of the sieved inverse theorem and the carry argument

Verification worker, 2026-12-30 14:06 UTC. I reviewed the following
source revisions. No gap emerged in the arguments below.

| Source under exploration | Git blob prefix |
|---|---|
| lead-dec30/sv-intro.tex | 405a4e118 |
| lead-dec30/sv-inverse.tex | f11681ae1 |
| lead-dec30/sv-equid.tex | e17a391ea |
| lead-dec30/sv-application.tex | 31070b9a3 |
| lead-dec30/cy-arc.tex | dd27416a8 |
| lead-dec30/cy-rectangle.tex | ee6e544f6 |
| lead-dec30/cy-return.tex | af8a49981 |
| simplification-dec30/squares-sieved-scalar.tex | 7821e0635 |

## Replacement of one vertex

Three independent origin predictions have a common majorant with
bounded mean by placing their three faces on disjoint sets of axes
in a single \(3k\)-cube. For the second moment the same observation
with two faces applies after averaging a character of the finitely
generated subgroup of the reals spanned by the labels. This
verifies the cost of putting \(\nu-\rho_M\) at the origin. The
estimate on that cost is independent of the possibly large
bound \(C_\eta\). Only after making this error small does one
use \(\rho_M\le C_\eta\).

Random rounding on distinct vertices gives a partial function
on the prime cyclic group with a positive absolute proportion of
defined exact zero-derivative cubes. The rounding cost on repeated
vertices is negligible after truncation. This meets the hypotheses
of [Manners, Theorem 1.3.3](https://arxiv.org/pdf/1811.00718#page=5)
with \(s=k-1\). Each retained origin value has original conditional
count at least \(\lambda\), so the agreement subset preserves a
positive count in the mixed problem. Iteration does not require
preserving the earlier witnesses. Fixing the increments last
preserves positive weighted mass at the unreplaced vertex. The
translated models give a model on the product nilmanifold.

## Sieve, nilmanifold and dilations

The local cube vertex tests have independent pairs at every prime.
Mixed terms in the Gowers norm of the difference have identical
products through \(B\). Tails cost \(O_s(\sum_{p>B}p^{-2})\).
The block truncations use moduli \(M^{o(1)}\) at fixed truncation.

The missing corner of a graded polynomial orbit is determined
by faces supported on zero sets of bits. Remove the proper faces
in increasing order of cardinality, using lattice faces for
compactness or their exact values for uniqueness. The lower
grade components vanish at each new step by the degree bound and
the previously removed vertices. The indicated subgroups are
rational, so lattice reductions stay bounded. The top face is
trivial since the cube dimension exceeds the largest grade.
The extra circle coordinate \(t/(2M)\) represents all continuous
interval tests on a closed half circle. The volume lower bound
for completions is uniform through both endpoints.

The fixed finite cover in the dilation lemma poses no further
restriction. For fixed integer \(d\), the lattice of the larger
curve group is preserved by \(\sigma_d\). Thus the transition
between representatives at \(t\) and \(dt\) is in this discrete
lattice, yielding finitely many possibilities on bounded coordinate
sets. The unsieved prime divisor variance gives a pair \(d,e\)
with positive mass of \(dt,et\) both in the agreement set. The
limiting full weighted coordinate law is absolutely continuous,
so a nonzero polynomial cannot vanish on a positive mass sublimit.
The triangular map has diagonal \(d^{b+i}-e^{b+i}\) in degree
\(i\), including the nonzero constant entry.

For the converse, at \(p>M^{1-\tau}\) the identity
\(\nu(pa)=\nu(a)\) applies. In the Euler product bounding
\(\sum_{a\le M^\tau}\nu(a)/a\), omitting the sieved primes
cancels their normalizing product. The loss here is \(O(\tau)\)
for sufficiently large \(M\) at each fixed \(\tau>0\).
Theorem svrecip for \(k=3,b=1\) supplies the hypothesis of
the scalar reduction in notes 201–203.

## Short arcs after observing the primes

The count of divisors outside the exceptional set is valid after
conditioning on the observed moduli and the sieve, by the one
and two divisibility tests on long progressions. Dirichlet
approximation at scale \(\sqrt H\) leaves \(O(1+k/q)\) classes
in each block. The trivial bound first makes the denominator
polylogarithmic. A second sieve estimate on those progressions
costs a factor at most \(O(\sqrt k)\), making it bounded.
The small pieces of drift intervals together have size
\(O((1+\sqrt H)N^{1/5})=o(dH)\). The residue of the remaining
integer offset modulo \(Q\) is fixed, leaving boundedly many
possibilities even as \(Q\) grows. A common agreement prime
exceeds the cross-difference of any two candidate rationals.
The reduced denominator then divides two independently chosen
good moduli times bounded integers, so is bounded.

The four-weight rectangle uses a simple graph, as does the
six-weight bound for the third moment after conditioning on two
vertices. For a small common divisor \(h\), ignoring the primes
of \(h\) costs at most \(O(\sqrt h)\) in the normalizer. The
resulting tail bound is summable. Exact hit conditioning gives a
factor \(d\prod_{p\in I}p^{-1}\) after summing over legal residue
pairs. In particular arbitrary dependence of the perturbations
on the solenoid coordinates disappears at the row Cauchy–Schwarz
step. For recurrence, the basis tests give positive mass on each
closed shrinking neighbourhood of the annihilator in the limiting
measure. Their intersection meets the support by compactness,
which suffices with translation invariance.

## Elementary scalar alternative

In the simplification worker's proof, conditioning on \(m\bmod g\)
and \(w=(m+n)/g\bmod g\) makes each perturbation a row factor.
The normalization \(g^2 H(H\delta_0/g)/N^2=O(\delta_0/g)\)
matches the list law. After choosing the small-prime part \(d\)
of \(w\), the rough cofactor count costs \(O(H/(D\log N))\)
per dyadic range. The second row Cauchy–Schwarz step uses the
whole interval for the eliminated variable, so its denominator
scale is \(H\).

The numerator of the second difference of reciprocals is
\(g^2hk(2d+g(h+k))\). The two parallelograms share one corner,
making seven factors in the weighted count. For the gcd tests,
unit residues at the odd primes of \(g\) allow the claimed two
independent congruences even when one form is
\(2d+g(h+k)\). The seven-form sieve applies after removal of the
primes dividing the auxiliary modulus. The remaining rational
approximation is unique by \(D^7/H=o(1)\). The final pigeonhole
over residues \(d\bmod C_Bg^2\) loses \(O_B(g)\), already
accounted for by the new progression length. The same agreement
prime and common denominator argument then applies.

