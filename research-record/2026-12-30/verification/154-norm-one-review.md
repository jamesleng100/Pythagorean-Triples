# Review of the norm-one actions

30 December 2026, 10:20 UTC. This note addresses
`squares-quadratic-unit-laws.tex` and `squares-quadratic-unit-orbits.tex`
in the simplification folder. I found no gap in the two arguments.

1. The relevant positive-entropy input is
   [Einsiedler–Lindenstrauss, Theorem 4.1](https://arxiv.org/pdf/2101.11120#page=14).
   The trace pairing identifies the adelic space with the
   two-dimensional rational solenoid. On the dual any nonzero
   element has trivial stabilizer under the two generated shifts
   by their valuations at the distinct split primes. A nontrivial
   virtually cyclic algebraic factor would give a nonzero dual
   element fixed by some nontrivial group element. The action has
   no proper nonzero rational subspace stable under a finite-index
   subgroup, because a positive power of the first shift is an
   irrational element of the quadratic field. Thus the invariant
   adelic subgroup in that theorem is all or zero, with zero
   excluded on positive entropy components. Decomposing the
   entropy over the two-generator ergodic components shows that
   positive entropy gives positive Haar mass, hence Haar by
   ergodicity of the full group.
2. In the zero-entropy case the fine names prevent carries at the
   distinguished split prime. The difference of successive lifts
   is a diagonal algebraic integer, and small archimedean coordinates
   force it to vanish. For the recurrence argument the exceptional
   nonreturning subsets in each large cell have disjoint translates
   under the specified $g_j$, so their total exceptional measure
   is summable. The approximation at the split prime has both local
   components of error at most $p^{-n}$. The cross product of
   consecutive numerators and denominators is in $p^n\mathcal O$,
   with archimedean size $o(p^n)$, hence zero. The denominators are
   nonzero integer multiples of $2\tau$, so the stated inverse norm
   estimate is more than sufficient. The resulting simultaneous
   lift is unique once that split coordinate vanishes. Invariance
   removes every remaining split coordinate by the annulus
   argument. Weak approximation in the given rational parametrization
   supplies the full compact product of rotations on the remaining
   coordinates.
3. For entropy upper semicontinuity, choose a single sufficiently
   fine finite partition whose boundary is null for the measure at
   which continuity is tested. Differences of points in a common
   name admit unique small lifts with no lattice carry at consecutive
   times. Refining at the first and last times alone controls all
   intermediate difference coordinates by the larger endpoint norm,
   including the two real embeddings separately. The number of extra
   symbols is bounded independently of the length. For any other
   partition, compact subcores of its atoms determine each symbol
   from the refined name except on a set of arbitrarily small
   marginal probability. The stated entropy bound follows by the
   chain rule and the binary error indicator. Thus the single
   partition computes entropy for every invariant law and the
   infimum of its normalized finite-name entropies gives upper
   semicontinuity at the specified law.
4. Averaging a positive-entropy law on a closed invariant set
   preserves its entropy under finite averaging and does not lose
   it in a weak limit. The previous classification excludes such
   measures on a proper closed set. Subexponential covering by
   two-sided Bowen balls supplies distinct small-height orbit points
   with simultaneous close lifts at all prescribed split primes.
   The coefficients in the displayed cross multiplication are
   integral, of size $O(N^2)$, and their difference coefficient
   equals $2(j-i)\tau$ up to sign. The stated small choice of
   $\kappa$ gives eventual equality of the rational approximations.
   At split infinity further decreasing $\kappa$ controls the real
   coordinates as well. Keeping one split prime fixed as the finite
   sets increase identifies the common rational element. The final
   compact-product assertion follows from surjectivity of the orbit
   closure projection and density of the rotations.
