# Review of the density inverse and the middle norm

30 December 2026, 07:40 UTC

I checked the proposed two additions with their dependencies in the conditional lattice estimates, the growth and scale estimates, and the prescribed-class lemma. I found no new gap. The following points specify which uniformities and choices are needed.

## Density inverse

1. The infimum defining $V(U)$ is attained at fixed $U$ by considering the finitely many deletion sets and orthogonal projection at each. To prove the slope bound it suffices to take an initial set of primes where the remaining logarithm norm is large after **any** allowed deletion. Such sets exist even if a minimizer spends the entire deletion budget among small primes. In the bounded case compactness of sets of indicators and Fatou give the square condition.
2. In the outward estimates the cutoffs are exact. At the $j$th stage the old and current primes end at $X^{1-\beta/2}$, and the next shell goes through $X^{1-\beta/4}$. The second moment for the old primes uses the norm after subtraction and deletion. Excluded old primes cost $O(\eta)$ before any estimate on their values. The new primes have bounded total multiplicity depending on $a_0$ alone. A strict majority of the unconditioned class then bounds the affine old mean on all slopes of the weight. Applying the same estimates to the disjoint successful large-prime events gives the claimed recursion without conditioning any second-moment bound on a thin event. Only finitely many stages are used, so one can choose $K$ large and then $\eta$ small, independently of the subsequent tolerance.
3. For a failing prime the local density of the union of prescribed classes is $2(q-1)^2/q^3$. The two root lines do not overlap in primitive residues and each loses one lift fraction $1/q$. The smooth grid count with modulus $mqq'q q'$ has error $O(m e^{4U}/N)$ per pair, summable on the much larger final scale. The normalization of conditional grid measures is exactly the factor needed to integrate back to the unconditional measure.
In fact the Cauchy–Schwarz estimate on this exceptional set gives $H^2\ll\epsilon(H+H^2+o(1))$, sufficient for the asserted bound.
4. At a successful prime one must remove that prime from every old list, whether originally deleted or retained. The corresponding mean change in the retained case is $O(A/\sqrt q)$. Since $m q^2\le X^{\beta/10}$, all the conditional estimates apply. This restores a pointwise bound except on a set with reciprocal sum tending to zero with tolerance. It also gives a uniform dyadic growth constant for $V$ by summing over the old deletion set and new shell. The argument does not require the restored pointwise bound to be uniform in $\eta$.
5. The scale estimate sets the coefficients to zero at the failing primes but keeps those primes in the derivative tests. This allows the full prime density in the unit-interval interpolation. The mixed expansion and fourth-moment error terms are homogeneous quadratic and quartic in the coefficient bound. They remain valid if $V(T)$ tends to infinity more slowly than $T$ or faster than any prescribed power. The class varying measurably with $t$ is harmless because the main terms for all classes coincide after omitting $P$. The leading scale error constant is independent of the cutoff and tolerance, while thresholds and the little-oh errors can depend on the finite list. The dyadic lower bound then contradicts the upper bound obtained by letting these two parameters tend to zero.

## Many middle translations

* The local uniform limits of the normalized disk averages exist along subsequences by the annular lattice error despite the jumps at finite radius. Bessel uses only one of the two Gaussian primes over each split rational prime. Its contribution to the inner product is the corresponding value on the smaller disk multiplied by the phase and by $1/p$. This gives the weight $1/(p-1)$ as written. The two sets of bad integer translates have finite harmonic sum separately, so the common sequence forcing constancy works for every fixed pair of real arguments. Fourier inversion of a Gaussian removes the moving deterministic centre.

* After removing the logarithm, the small residuals have tight centred values and the large ones occur at primes of finite reciprocal sum. The equality of the two endpoint means leaves a deterministic drift independent of the slope. Removing the common coordinate factor at the inert primes introduces a tight error on each fixed class. No independence is required when comparing the dispersion of the middle norm to these errors.
* On the witness classes, each linear form in the chosen $u_p$ is nonzero as a functional at any interior slope. Avoid the finite union of scalar kernels, then choose the smaller sector before the large exponent parameter $K$. The tail control is uniform in the class with fixed prime support in the correct order of limits. The $d+1$ choices avoid the $d$ possible cancellations at each scale, allowing the class to vary. The initial zero-density hypothesis still passes to every fixed subclass by domination. Applying the scalar density inverse to the remaining index uses the same $P$ and $W$ for every tolerance, as required.

## Source at 07:41 UTC

```text
2e59dbeb386b7ff87b78ec54ccbf61c5390d6ce704cf3d4f6444f76ed0bdfffa  exploration/simplification-dec30/squares-density-inverse.tex
3021f7431d6c327cdecbfb48be90a490b7023df826299fd940e4ac24553e1ee4  exploration/simplification-dec30/squares-real-vector-middle.tex
```
