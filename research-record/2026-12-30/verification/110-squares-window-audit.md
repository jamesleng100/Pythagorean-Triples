# Review of endpoint dispersion and the scale windows

30 December 2026, 07:54 UTC

The endpoint and window arguments are consistent with the previously reviewed density inverse theorem. I found no new gap. The following checks make explicit the two changes to the small-prime comparison and the order of quantifiers.

## Rotation and angular comparison

The Fourier bound for the independent marked sum uses a uniform lower bound on the integral over subsets of a fixed interval of measure at least $\alpha$. For small $x$ remove a short interval about zero, then use quadratic comparison without wrapping. Above that range bound the measure where $ux$ is within $\delta$ of an integer by $O(\delta(|I|+1/|x|))$, which is uniform. This suffices for a Gaussian test and gives the required uniformity in its centre.

I checked the angular version against the inclusion-exclusion proof of the small-prime lemma. For a fixed retained subset the coefficient is a sum of at most $2^{|U|}$ signed indicator functions of angular unions, where each has at most $A$ component intervals. For every residue pair the discrepancy is bounded using the original grid estimate and the additional factor $O(1+A)$. Thus the final truncated comparison costs $O((1+A)N^{-3/5+o(1)})$. This tends to zero with $A$ fixed, and the pointwise binomial majorant for all the omitted terms is unchanged. In particular the majorant governs the entire angular union before taking a union bound on the independent model. This avoids requiring the leading error to be smaller than the reciprocal of the number of clusters.

The four rotated quadratics have disjoint projective roots outside the fixed exceptional primes. A proportionality would require an axial or diagonal quotient of the two Gaussian primes, impossible by their different odd prime norms. For the Gaussian frequency integral the weight on the middle form is constant at $-2$, so its value at the common factor cancels after the norm rotation. The normalized diagonal bound is $\ll H^{-1}$. For each distinct pair the remaining threshold sets are signs of functions in one finite-dimensional real analytic space on a compact angle interval. An identically zero linear combination is treated separately.
For all other combinations, compactness of the unit sphere of coefficients in a basis and Rolle's theorem give the uniform complexity bound. The list of Gaussian primes is fixed first. All leading errors can then be made arbitrarily small for the finitely many pairs without depending on this complexity. The angular comparison and small-prime dispersion then pass to the limit at fixed choices.

## Windows and the local inverse

The earlier inverse uses good classes at only finitely many outward scales, followed by the signed test throughout $T/2<\log X<T$. The cutoffs $U/2$ and $2a_0 U$ cover every outward assignment including the last one. The finite dyadic iteration stays in the stated larger window. Its constants are independent of the selected finite class list and the displacement bound, so taking the tolerance small before selecting windows is legitimate.

At fixed $k$, the minimum radii $D_{j,k}$ tend to infinity by testing on a fixed set of reciprocal mass larger than $k$. At large scales the minimizers are attained by restricting the slope to a bounded interval at each candidate upper bound on the radius. When the endpoint sum equals $k$ at the upper end of the chosen window, the sum at the lower minimizing radius and the same slope is at least $k$ by continuity and minimality. A radius increase by $1+k^{-3}$ leaves at least $k(1+k^{-3})^{-2}$, so the cost of the whole outer shell is $O(k^{-2})$ in the clipped norm. The monotone increase argument uses the common subsequence at each fixed $k$, followed by a diagonal choice of one window for each growing $k$. For any fixed window factor and small-prime exponent, all relevant powers $N^\theta$ eventually lie strictly inside these chosen scales. This gives uniform endpoint dispersion on the windows by the sequential criterion, while the good-class support and weight in the remaining scalar inverse stay fixed.

## Source at 07:55 UTC

```text
d9742da4ef314dbe05d1e91483ad54d641bd51e1b4a2dca2429040ec0c1a0d40  exploration/simplification-dec30/squares-real-vector-endpoint.tex
8a19d4ca07887fe0f87f5b3c69a70f11989e526e363650e2b0a0ea1cf21071ba  exploration/simplification-dec30/squares-real-vector-windows.tex
```
