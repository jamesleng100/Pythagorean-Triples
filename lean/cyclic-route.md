# Cyclic estimates and moving factors

The main manuscript is [the simplified finite-colour draft](../partition-simple.tex). This guide records the mathematical interfaces for the linear estimates and the plan for §15. See [the work log](work-log.md) for compilation status. The full partition-regularity theorem remains conditional.

## Linear estimates

[CubeCriterion](Pythagorean/CubeCriterion.lean) uses a single [structure hypothesis](Pythagorean/CubeStructure.lean), motivated by [Frantzikinakis and Host, Theorem 8.1](https://arxiv.org/pdf/1403.0945). On a prime cyclic group a multiplicative phase padded by zeros is a convolution with a common bounded kernel plus an error small in a Gowers norm. The kernel changes slowly under a fixed step. The hypothesis specifies all these bounds uniformly over the phases. [FHConclusion](Pythagorean/FHConclusion.lean) now supplies this estimate from the [additive inverse hypothesis](Pythagorean/HKInverse.lean). The [proof guide](host-kra-route.md) explains the full structure theorem and the unconditional order-two case.

[CubeBound](Pythagorean/CubeBound.lean) proves the generalized von Neumann estimate by repeated Cauchy–Schwarz. Each other factor is invariant under a direction which gives a right inverse to the designated form. [CubeAxis](Pythagorean/CubeAxis.lean) takes care of a boundary parallel to the designated form. After extracting a fixed dilation, the corresponding box constraint is absorbed into the length of the interval. [CubeIntegral](Pythagorean/CubeIntegral.lean) deduces a common finite set of interval and residue tests. The tests are chosen before the character. [CubeLines](Pythagorean/CubeLines.lean) applies them to the principal-unit argument. [CubeRotated](Pythagorean/CubeRotated.lean) writes the rotated grid as four phases and four coordinate masks.

## Scalar means

Let $B(t)$ be a limiting mean on the scale $e^t N$. The Bessel estimate uses the limiting orthogonality of centered divisibility indicators. Multiplication by a prime multiplies the phase by a scalar of modulus one. This scalar cancels in $B(t+h)\overline{B(t)}$. The [Gram identity](Pythagorean/SignalGram.lean) follows from stability under prime dilations, a gap between nearby prime logarithms outside a sparse set, and iteration. Here a set of primes is sparse if the sum of its reciprocals converges.

When $B(0)\ne0$ the quotient $B(\log q)/B(0)$ defines a locally continuous character. The [twist implication](Pythagorean/SignalTwist.lean) gives a summable discrepancy at primes. To test any residue, [SignalResidue](Pythagorean/SignalResidue.lean) expands the indicator by averaging over the action of the units on that residue. This includes nonunits and zero. [SignalProgression](Pythagorean/SignalProgression.lean) gives the aperiodic result.

## Comparison for §15

For moving phases tending to one on each fixed integer, [SignalUniform](Pythagorean/SignalUniform.lean) targets a common interval mean on all fixed progressions. The finite twists use a separate [sieve observation](Pythagorean/SignalAvoid.lean). Every unit class has a positive representative with all prime factors outside a prescribed sparse set. The [centered estimate](Pythagorean/CubeReplace.lean) uses the same convolution kernel for the phase and the constant one. [CubeMoving](Pythagorean/CubeMoving.lean) compares a joint law on the eight forms with the independent interval laws on each fixed lattice residue class. Both sides carry the mass of the class in the box. This convention also handles empty cells.

[LocalRational](Pythagorean/LocalRational.lean) proves [FourierProfile](Pythagorean/PrincipalSignals.lean) in characteristic zero under cyclic structure. The relevant quotient maps are eventually trivial at each fixed prime outside a sparse set. The comparison has the following steps.

1. Remove the low primes at a cutoff independent of the sparse set. Fix their valuations by conditioning on residue classes, discarding the exceptional high valuations. This gives a bounded list of low-prime multipliers.
2. Split the remaining homomorphism into a part supported on the fixed sparse set and a moving part. Approximate the former by a product of periodic factors at finitely many primes. Count the discarded points by summing the single-line fibre bound.
3. Allow all character tests to vary in the moving comparison. Condition on a fixed congruence and average the periodic factors over the remaining residues. Fixed translations change the sample by a boundary of negligible relative size.
4. At any high prime $p$, a valuation factor equals one away from multiples of $p$. Away from the fixed determinants the individual forms, and each pair of forms, are uniform on the corresponding residue ring. The error in comparing a joint product with independent factors is $O(p^{-2})$. Summing these errors permits a cutoff independent of the sparse set.
5. [Keep a cell](Pythagorean/LocalKeep.lean) when the weighted error, including twice the number of points with at least one exceptional form value, is at most half the tolerance times the cell size. Summing over the discarded cells bounds their total mass. [LocalExperiment](Pythagorean/LocalExperiment.lean) converts the remaining weighted error to a conditional error. In characteristic zero the low table has period $Q$ independent of the sparse set, so even the number $Q^2$ of cells is uniform.

[Positive characteristic](prime-route.md) also requires the local unit characters and dispersion for the cyclic shift described in [the principal-unit guide](principal-route.md). The [additive estimate](Pythagorean/DriftCriterion.lean) now follows from cyclic structure. The [dynamical representation](Pythagorean/LabelExtension.lean) remains a separate hypothesis.
