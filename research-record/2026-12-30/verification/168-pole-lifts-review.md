# Review of the squarefree and local lifting steps

Verification worker, 2026-12-30 11:22 UTC. The four sources under
exploration/simplification-dec30 are squares-pole-squarefree,
squares-pole-euler, squares-pole-bridge and squares-pole-lift.
I reviewed the respective TeX blobs
4a54f5e9249e3ec574682b4c18640f8a8d72720b,
ab0f67c3639e03ff7c99e520affeab625c051e68,
a5ce76c1333edfe4211122b943cfe9851bc90d1c and
924cd1fc9c40d6c1f70ed947e1faab8e6e5231b0.
One ambiguity in the bridge was corrected in the subsequent blob
95318c180675796c12f2ac021699fbf2cc91c728.

## Finite defect on the squarefree-denominator subgroup

The scalar expansion can be restricted to a dense subset on which
the finitely many denominator forms are squarefree away from a fixed
finite set. The generic shifts belong individually to that same
subset. Each fixed expansion uses denominators of valuation at least
$-1$ off that set, since only simple poles occur. The finite carry
rules for the map $\pi$ then apply. The collision test uses exact
valuation one at the selected prime, so discarding higher components
leaves its order-$p$ contribution unchanged. The resulting exclusions
still have divergent total probability. The subgroup $eH$ has finite
index since only the finitely many primes dividing $e$ need generators
besides integer classes. Replacing $g$ by its central powers with a
bounded coset correction therefore has finite defect. The last
digit argument uses only order one, where the successful residue
conditions leave the entire primary component intact.

## Local laws and the metric

At a large prime each pole chart carries normalized Haar measure.
The inverse function $1/P$ is a measure-preserving coordinate to
$p\mathbb Z_p$ there. This gives the claimed shell probabilities,
including the factor $p+1$ from projective sampling. For the sum of
$k\ge3$ samples conditioned to be integral, the individual Fourier
coefficient bound follows from [Polymath, Lemma 4.2, page 2096](https://msp.org/ant/2014/8-9/ant-v8-n9-p.pdf#page=72).
The simple pole excludes the Artin--Schreier exception. Omitting
the all-critical event costs $O(p^{-k})$, and Parseval gives a
summable $O(p^{1-k})$ excess in squared density. Modifying that
event does not change the quotient coset law. Product absolute
continuity follows by the bounded density martingale and the
tail coupling.

The nonsingular eigenfunction calculation uses Fourier expansion
in the Haar variables and then the real variable modulo one.
The remaining multiplier on $1/p$ has residue $b_p+r-l$ at all
large primes. Haar averaging on the order-$p$ shell gives a loss
comparable to $1/p$ whenever that residue is nonzero. The scalar
condition follows by integrating out further coordinates, and so
does ergodicity by the tail law in the trivial case. The spectral
argument for Hilbert-valued functions works by constant norm and
Fubini on a countable sum of cyclic representations.

Simultaneous integrality is forced by the compact Haar factors for
the reference measure, and for the sample measure by local
Riemann--Lebesgue at fixed primes and the uniform conductor estimate
at large primes. Full support of the large local arguments follows
by inverting a neighbourhood of a simple pole. The weighted metric
is complete by coordinatewise limits and Fatou. The finite-grid
tail estimate is uniform along varying small characters since the
sum of $O(1/N)$ errors over the relevant primes is $o(1)$. This
justifies spectral approximation in the strong topology. In
infinite measure the Lipschitz calculus vanishing at zero and a
finite-measure exhaustion from full support give the asserted factor.

## Two-range bridge

The independent domination of the numerator and denominator pair
uses bounded multiplicity of the integral linear substitution.
Conditional on the denominator, the residue domination by twice
uniform gives independent Haar coset models after the Chinese
remainder theorem. The two prime ranges need separate domination
only. At primes up to the size cutoff, the increment coupling has
the required two marginals by symmetry and the shell lower bounds.

The unbounded tail required a clarification. At $p>X$ every
increment is integral. Applying the increment kernel conditional
on a zero coset there at infinitely many primes could destroy
absolute continuity because the comparison model has order-$p$
mass comparable to $1/p$. The corrected text draws identical
reference cosets on this tail and translates the Haar point within
its coset in the second pair. This gives exact reference marginals.

## Character lift

The small defect criterion at the sampled slope forces integral
local coordinates for the defect character. Since both real
parameters tend to zero, the rational diagonal correction is zero.
The weighted carry bound follows. The finite-rank local chart on
the compact dual uses extension of real coordinates by divisibility.
Wrapping the real box uses boundedly many carries, so the mean
defect probabilities have finite reciprocal-weighted sum.

For a phase of small error probability, comparing its two translated
ratios at independent points gives the asserted majority character
by a union bound. The torus frequencies vanish by the equation
$p n_j=-b_{pj}$ with $0\le b_{pj}<p$. The compact remainder lies
in the $p$-torsion of the quotient dual. Averaging on a smaller
interior box and translating once gives the uniform local tail
bound also for negative real coordinates. Lifting each quotient
value to a bounded real box gives only finitely many defects in
the finitely generated kernel group. Finally normalized Haar on a
neighbourhood of zero gives the stated tightness test by Fourier
decay. I found no further issue.

