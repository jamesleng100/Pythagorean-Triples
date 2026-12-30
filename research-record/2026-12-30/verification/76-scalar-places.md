# Detection on local square groups and the heavy-tailed example

Verification worker, 2026-12-30 06:32 UTC. I reported an algebraic typo in the single-place commutation identity. The corrected draft now reads
\[
 (n^2-1)Z_q^v
       =Z_q^v\circ T_n-Z_q^v+q^2 Z_n^v-Z_n^v\circ T_q .
\]
This follows by equating $Z_{nq}^v$ and $Z_{qn}^v$. Both corrected terms still tend to zero in probability in the application. I found no further problem in the theorem, image lemma or example.

## Local formula and detection

The limiting slope measures on each fixed grid and sector are absolutely continuous with respect to the full model, so poles and zero directions at the finitely many places are null. The two square ratios converge in law to $(a,b)$ with $a+b=1$ coordinatewise in the local fields. The initial Haar integration at three fixed frequencies gives the matched triple outside zero-density slope sets. The remaining scalar expression is the integral of a bounded continuous function of $(a,b)$. Strong continuity handles the base functions and convergence in probability of translations, followed by a bounded character, handles the phase in $L^1$. Joint measurability follows by countable Borel simple approximations on the target $L^0$ space with summable metric errors. Such approximants have measurable representatives, and taking pointwise limits where they exist gives a representative at every parameter up to its own null set. Bounded fibre convolution extends the limit to the original inputs.

On a free invariant conull Borel set the Borel map $(c,u)\mapsto(R_cu,u)$ is injective and has a measurable inverse on its image. The identity $a+b=1$ gives recovery of $b$ from $a$, and recovery of both from $a/b$ since $1+a/b=1/b$ has no zero coordinate. Any two points of the actual sample therefore determine all parameters. Products of partner tests generate the two-point sigma algebra under the possibly singular pair law. They detect the chosen nonzero coefficient multiplied by the phase, which still has nonzero norm by the fixed one-state marginal. Exact extraction uses only a pair of matched partners, so the designated input need not be a finite Fourier sum. Cauchy–Schwarz gives the corresponding mean-square necessity.

## The image of the finite local field

For each rational $c$, the convergence hypothesis gives convergence of real-part expectations uniformly for integers $n\equiv1\bmod p^k$ as $k\to\infty$. This is the sequential definition of convergence in probability at the local point, followed by boundedness. Averaging $n=1+p^k m$ over $m$ therefore permits taking the average limit at each $k$ and then letting $k$ grow. Weyl cancellation gives zero at an irrational angle. For a rational angle whose reduced denominator has prime-to-$p$ part $d>1$, the limiting periodic average has real part strictly below one. The residue $n=0\bmod d$ has positive weight and gives a nontrivial phase since the remaining numerator is coprime to $d$. For $d=1$ the average equals one eventually. Bounded convergence forces each tested value to be a root of unity of $p$-power order.

The values at $p^{-j}$ give compatible residues modulo $p^j\mathbb Z_p$ of a single point of $\mathbb Q_p$. These suffice because multiplication by every integer prime to $p$ is invertible on the group of $p$-power roots of unity. This proves the image statement simultaneously at all rational frequencies. Borel inversion suffices for measurability. No topological embedding of $\mathbb Q_p$ into the solenoid is assumed. Applied to the corrected commutation identity this gives the claimed image containment at rational times.

## Example

For $a=p^{2n}h$ the valuation coordinate $n$ is locally constant and $h$ acts by continuous multiplication on the compact square units. The base is free off the periodic sequences, and the translation is continuous in probability by the fixed local shift count and continuity of $p$-adic multiplication. Composition of the affine maps follows by multiplying the additive cocycle identity for $C(n,y)$ by the two unit factors and the original $u$. At rational times the valuation generator supplies the Bernoulli shift and the rational units give a dense subgroup on the other coordinate. This proves ergodicity. Composing a unit character with the squaring homomorphism yields a Dirichlet character away from $p$, and the Bernoulli spectrum is confined to the valuation parameter at $p$. Thus the base is pretentious. The off-base orthogonality argument used in note 72 applies unchanged.

For a putative transfer, all integer unit times have zero translation. The image test gives a measurable $p$-adic lift. Iterating time $p$ produces the displayed sum of the independent noises with factors $p^{2j}$. The left side is tight on $\mathbb Q_p$ by equality of the marginal laws before dilation and the contractive factor. Conditional on the radii and on $u$, convolution on nested additive balls gives Haar probability on the largest ball. Its exponent exceeds each fixed $k$ in probability by the divergent sum $\sum_{j\ge0}(k+2j+2)^{-1}$. The conditional probability of any fixed ball about zero of radius $p^b$ is at most $\min(1,p^{b-A_n})$, which tends to zero in expectation. This contradicts tightness. Nonzero rational frequencies have the same obstruction by division on the solenoid.

## Source digest

    a86cd4725eda0346189499f5420fa6dc43ac5cb93d6153a99ec0f0ede7eed85f  exploration/lead-dec30/scalar-places.tex
