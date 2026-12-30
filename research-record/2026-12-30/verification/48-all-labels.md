# Arbitrary-rank label equations and the leg-only condition

Verification worker, 2026-12-30 05:01 UTC

I checked the application in the lead worker's ordinary-all-labels section. The main deductions work. The following measurability clarification permits the weakest natural reading of its hypotheses.

## Compact groups from the individual orbits

If only individual label orbits are assumed measurable, a prescribed field of compact groups need not itself have measurable two-label orbit data. For instance the full general linear group and the special linear group on $\mathbb F_3^2$ are each transitive on nonzero vectors. They give different distributions on ordered bases under normalized Haar probability. Arbitrary assignment of these two groups using a nonmeasurable parameter set cannot be detected from their individual orbits.

Before forming the probability lift replace $K_b$ by
\[
 \widehat K_b=\{g\in\operatorname{Aut}(M_b):
             gv\in K_bv\ \text{for all }v\in M_b\}.
\]
This group is compact as a closed subgroup of the product of the finite permutation groups of the individual orbits. It contains $K_b$ and has exactly the same individual orbits. The isomorphisms $h$ transport it by conjugacy and still compose up to the enlarged groups. All the hypotheses and conclusions about single orbits and the passing test are unchanged. Its finite tuple orbits are measurable. Prescribing finitely many images, a compatible global permutation exists if and only if every finite subsystem of the prescribed images, permutation constraints and additive equations has a solution. This follows by compactness. The finite tests are measurable in a countable enumeration and Haar measure induces the uniform law on each finite tuple orbit. Thus the Haar sampling in the section is justified even with only individual orbit measurability. If joint orbit data are assumed initially, the original $K_b$ can be used directly.

## Relative mixing from one ratio

For $F=f\otimes\bar f$ on the relative square with $f$ bounded and centred, all the pairings of $T_r F$ with $g\otimes\bar g$ are nonnegative conditional mean squares. Hence the modulus of each twisted averaged pairing is bounded by the corresponding untwisted one. These tests span all elementary tensors by the complex polarization identity, so weak convergence to zero follows for each character twist. Off $\mathscr P$ the untwisted scalar averages vanish, and pretentious twists preserve the complement. On the pretentious spectrum the leg averages have the limiting scalar multiplier $\ell$. Strong convergence follows by bounded convergence. The countable $d_0$-dense list of twists suffices by continuity at one, proving absence of pretentious spectrum for $F$. The separated estimates and the second independent-leg estimate follow. In particular the one-ratio hypothesis alone is enough to apply the ordinary characteristic factor theorem on any relative system.

## Orbit lifting and descent

The pullback cocycle is obtained on the product over $b$ of the Haar cosets with the identity coordinate fixed. Under time $q$ its new coordinate at $t$ is $d_q^{-1}d_{qt}$. Composition is exact by cancellation. For $q\ne1$, conditional on $d_q$, all coordinates except $1,1/q$ have independent prescribed Haar laws by conjugacy and composition up to $K$. The coordinate at $1/q$ has its prescribed marginal by inversion, establishing invariance. The identity coordinate causes no defect since $h(1,b)$ lies in $K_b$ by the assumed composition law.

On the Haar dual extension, the leg estimate for two characters is the corresponding hit estimate. Input and output indices depending on the lift can be truncated separately by the two invariant marginals. Uniformly bounded finite-sum approximations of arbitrary bounded tests are obtained by clipping and polynomial approximation on compact disks. This proves the leg estimate for bounded functions, hence the required relative mixing.

An unaligned solution of positive upper probability would have all entries outside $N$ by the one-entry theorem. Restrict at the inputs and bound the three orbit sizes by their fixed marginal laws. Even after the cocycle is fixed, every orbit solution is realized by some triple of indices in these lists, since each $d_{P_i}$ maps the full indicated orbit onto the full target orbit. One fixed triple therefore succeeds with positive upper probability. Mark the exact product event at the lifted initial base. The even larger sated extension preserves the Haar law of the original fibre. The identity remains a match on the limiting marked event. The type-alignment theorem now places one such character in the order-two passing group on a positive-measure subset of its input domain.

For any passing comparison phase $G$ on this last extension, at its output fibre the powers whose classes lie in the original character group have exponents in a subgroup of $\mathbb Z$. At a success this subgroup contains $a^2$, so its least positive generator $c$ divides $a^2$ and $[G^c]$ gives a genuine label $w$. By truncating the generator and label indices under the fixed output marginal one obtains a fixed finite list of comparisons downstairs, allowing the original ambiguity orbits. No torsion can be cancelled in this argument. The resulting orbit test depends only on the original base point and sample. Restrict the projected input measure to a domain where its density is bounded below and convert its errors into errors under the original base measure. Membership in $N$ follows there, a contradiction to the restriction. This establishes the claimed arbitrary-rank consequence.


## Source versions and SHA-256 digests

```text
1d998a3295b92c38b3d2d239895ad3ff338122be72366deaed38444cb4856eb8  exploration/lead-dec30/ordinary-all-labels.tex
19494d70dbba72343ec2835c809ccf45768e80a16a5f0649b31c0ecd7665d853  sections/partial-division.tex
bacf3f0f763ae9f624a658adf702744d84feab84107f7ef5d662107e80a2838f  sections/ordinary-tight.tex
```
