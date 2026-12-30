# Pythagorean triples and finite colourings

**Research draft for independent checking.** Start with [Partition regularity of Pythagorean triples](finite-colours.pdf). Theorem 1.1 proposes a proof for every finite number of colours and a strengthening for probability-preserving actions of the positive rationals. The argument is provisional and needs independent mathematical review.
See the [work log](work-log.md) for progress and the [review record](research-record/reviews.md) for the internal checks, corrections and precise manuscript versions.

**Revision of [Hexagon v2](https://hexagonmath.org/2612.11841v2).** The [57-page PDF](Pythagorean.pdf) and [single-file source](Pythagorean.tex) preserve the numbering of James Leng's preprint. Section 11 makes the finite set depend on the tolerance. Section 18 defines field independence on finite tuples. See the [two mathematical edits](research-record/hexagon-v2.patch) and the [source and page comparison](research-record/hexagon-v2.md). This version is available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Build it with `make Pythagorean.pdf`.

**Individual inputs and pairs.** The [nine-page inverse theorem](individual-inputs.pdf) ([source](individual-inputs.tex)) gives a proposed [spectral test](ordinary-inverse.md#individual-inputs-and-pairs) for ordinary averages. Theorem 1.1 reduces the scalar problem to a single sequence of weighted translations. Theorem 5.1 gives a necessary and sufficient test for a fixed leg and hypotenuse to admit a partner with nonzero upper scalar mean square. It also gives an individual test on the hypotenuse. Theorem 1.2 uses one common measurable set for the two legs. These results rely on the earlier drafts.

**Signed averages on the corrected system.** The [20-page draft](signed-profiles.pdf) ([source](signed-profiles.tex)) proposes that [ordinary pretentious projection suffices](ordinary-inverse.md#signed-averages-after-changing-coordinates) after a change of coordinates on an extension. For scalar mean square use the sum of its individual spectral cosets. The result concerns the transformed inputs. Its proof depends on the arithmetic and ergodic arguments below and is under review.

**Concentration on the Pythagorean conic.** A [15-page standalone paper](concentration.pdf) ([source](concentration.tex)) proposes an arithmetic inverse theorem for $s^2g(s)+t^2g(t)$ with an arbitrary completely additive real or $p$-adic function $g$. It characterizes concentration in translates of fixed balls by [conditions on prime values](ordinary-inverse.md#concentration-on-the-pythagorean-conic). Section 7 gives a simultaneous criterion over the adeles. Section 8 gives examples with a positive probability of escape to large primes even though each fixed finite set of local coordinates converges.

**A smaller factor for the corrected profiles.** The [eight-page note](procyclic.pdf) and [source](procyclic.tex) give a sufficient factor for scalar mean square in Theorem 1.1. It adds one procyclic extension to the spectral coset factor after adjoining the local units. [Section 4](ordinary-inverse.md#the-procyclic-factor) gives one signed test requiring the full group of 3-adic integers for a fixed choice of coordinates.

**Inverse tests for arbitrary actions.** The [22-page paper](stationary-descent.pdf) and [source](stationary-descent.tex) propose an inverse theorem for ordinary scalar correlations. The most direct statements are [Theorems 7.1 and 8.1](ordinary-inverse.md#descent-and-a-one-input-bound-for-arbitrary-actions). The first gives exact one-input tests using limiting laws and a structural criterion for invariant families of phase orbits. The second bounds scalar mean square by a seminorm using one spectral projection on a relative square. They depend on the notebook’s canonical factor and tensor theorems and the two papers below. All three drafts await independent verification.

**Ordinary correlations.** The [13-page note](moving-labels.pdf) gives an independent proof of the least characteristic factor in scalar mean square for either leg in a class of affine systems. It includes the [one-input seminorm](ordinary-inverse.md#moving-fourier-labels-and-a-conditional-square) and a common rational Fourier factor in every slot for both scalar problems. It permits infinitely many prime heights and countably many cosets of pretentious characters on the normalized label bundle. See the [single-file source](moving-labels.tex).

**Which translations contribute.** The [31-page companion](adelic-lift.pdf) and [source](adelic-lift.tex) give a criterion for nonvanishing at some rational frequency in the same class. Theorem 1.1 and Corollary 10.3 require an adelic lift of the translation cocycle and a positive probability of returning to a compact set. See the [statement and proof outline](ordinary-inverse.md#which-translations-contribute). The [individual-input paper](individual-inputs.pdf) gives a further test in terms of weak operator limits. Evaluating those limits for general systems remains open.

**How to use the longer draft.** The [533-page research notebook](pythagorean-triples.pdf) retains earlier special cases and alternative proofs. The finite-colour argument concludes by page 144. Pages 144–179 cover weighted scalar averages and density. Pages 180–531 principally address inverse problems for ordinary averages. The shorter finite-colour proof and the moving-label note can be read independently of the notebook.

The notebook also proposes a sharp density result in [Section 43](sections/density.tex). A set of upper density strictly greater than $1/3$ along any multiplicative Følner sequence must contain a Pythagorean triple. The threshold is attained by triple-free sets.

- [Standalone finite-colour proof](finite-colours.pdf) and [single-file LaTeX source](finite-colours.tex)
- [Full manuscript with inverse theorems](pythagorean-triples.pdf) and [LaTeX source](main.tex). The finite-colour claim here is Theorem 37.9 in [Section 37](sections/sensors.tex).
- [Separate three-colour proof](three-colours.pdf) and [LaTeX source](three-colours.tex) share the early [source sections](sections) of the full manuscript.
- [Three squares in arithmetic progression](squares.pdf) and [LaTeX source](squares.tex) address a separate multiplicative-density question.
- [Pairwise independence and symmetries of limiting correlations](layouts.pdf) and [LaTeX source](layouts.tex) develop an application of the ordered arrays from work on Rokhlin's problem.

<details>
<summary>Guide to the earlier inverse results in the long notebook</summary>

**Scalar inverse theorem draft.** [Theorem 117.1](sections/scalar-return.tex) proposes a bound on a single input for arbitrary actions. If the ordinary signed scalar average has upper absolute value $\delta$ with inputs bounded by one, every input has return seminorm at least $\delta^3$ over the pretentious factor. For scalar root mean square use the factor allowing countably many cosets. See the [test and proof outline](ordinary-inverse.md#direct-bounds-for-the-scalar-integral).

**Exact test for fixed affine labels.** [Theorem 128.1](sections/scalar-escape.tex) proposes an equivalence on every ergodic stationary base. An affine label contributes precisely when its translation has an adelic lift over the pretentious factor whose two sampled translations have a sum retaining positive mass on a compact set. This also gives the least sufficient factor in scalar mean square for either leg. See [the test, assumptions and proof](ordinary-inverse.md#exactly-which-affine-labels-contribute).

The [prime sum in Theorem 129.1](sections/scalar-separated.tex) evaluates the test for infinitely many places acting separately. [Sections 130](sections/moving-finite.tex) and [131](sections/moving-local.tex) cover [moving labels in finite invariant families](ordinary-inverse.md#moving-labels-in-finite-invariant-families).

**Infinite moving families.** [Theorem 134.2](sections/sigma-joining.tex) gives a [joint return test](ordinary-inverse.md#infinite-moving-families-without-heights) when the normalized action is pretentious and the counting space has no real or prime height. [Section 135](sections/sigma-examples.tex) treats a recurrent random walk and a suspension with a common drift.

**Prime heights with general pretentious spectrum.** [Theorem 153.1](sections/height-factors.tex) gives the least mean-square factor in either leg when [only finitely many primes have heights per ergodic component](ordinary-inverse.md#finitely-many-prime-heights-per-ergodic-component). The [moving lattice](sections/height-lattice.tex), [lift](sections/height-lift.tex) and [escape argument](sections/height-escape.tex) allow a different prime list on every component and arbitrary real heights.

**General pretentious spectrum allowing a real height.** [Theorem 148.1](sections/real-adelic.tex) and [Theorems 149.1–149.2](sections/real-return.tex) remove the exclusion on real heights in the [joint return problem](ordinary-inverse.md#general-pretentious-spectrum-allowing-a-real-height). A mixing example separates the least hypotenuse factor from the least leg factors. [Theorem 146.1](sections/unit-moving.tex) and [Corollary 147.1](sections/unit-specialization.tex) give more explicit descriptions for compact twists.

**Real heights.** [Theorem 138.1](sections/real-factor.tex) gives [one least factor](ordinary-inverse.md#one-least-factor-on-a-real-flow) in all three positions, for both the signed average and the scalar mean square, when the normalized action on the counting space extends to a real flow. The [orbit theorem](sections/real-bridge.tex) reduces arbitrary measurable translations to additive homomorphisms and [Section 137](sections/real-orbits.tex) gives the individual tests.

**A single prime height.** [Theorem 142.1](sections/prime-factor.tex) gives a [least factor in each slot](ordinary-inverse.md#a-single-prime-height) for scalar mean square when the normalized action extends to the multiplicative group of a local field $\mathbb Q_p$. [Proposition 143.1](sections/prime-example.tex) shows that the actual group of labels can be strictly smaller than its rational span, even at rank one.

**Exact inverse theorem on local bases.** [Theorem 121.1](sections/scalar-local-converse.tex) handles affine square dilations with arbitrary measurable translations over an ergodic base action of finitely many local square groups. A Fourier label survives in scalar mean square exactly when its translation extends continuously in measure after a change of coordinates. For a free base action this also characterizes the ordinary signed average. [Theorem 120.1 and Proposition 120.3](sections/scalar-places.tex) give full signed detection even with no transfer. See [the proof outline](ordinary-inverse.md#an-exact-local-inverse-theorem).

**Descent on arbitrary stationary bases.** [Theorem 126.1](sections/scalar-kernel-descent.tex) proposes that every contributing translation in the affine model is cohomologous to one on the pretentious factor itself. [Theorem 125.1](sections/scalar-product-additive.tex) gives the additive identity needed for infinitely many prime units. See the [proof outline and independent argument](ordinary-inverse.md#descent-to-the-pretentious-factor-on-all-stationary-bases). [Theorem 127.1](sections/scalar-adeles.tex) gives an [adelic form of the surviving translations](ordinary-inverse.md#an-adelic-cocycle-for-each-surviving-translation).

[Theorem 122.1](sections/scalar-local-stationary.tex) extends the criterion to ergodic stationary bases for which **only the pretentious factor** has local parameters. [Theorem 123.1](sections/local-signed.tex) treats the signed question with a kernel in that local action. The [descent argument](ordinary-inverse.md#only-the-pretentious-factor-needs-local-parameters) explains the different roles of the two spectral factors.

**Conditional inverse theorem draft.** [A short guide to the test on one function](ordinary-inverse.md) covers the hypotheses, statement and proof dependencies. [Theorem 101.1 and Corollary 101.2](sections/ordinary-characteristic.tex) propose a characteristic factor for the ordinary triangle for every multiplicative action. The proof is under internal review. [The guide below](#a-quadratic-characteristic-factor-for-arbitrary-actions) explains the hypotheses and the distinction from a convergence theorem.

</details>

The [research record](research-record/README.md) contains the original prompt, a [timeline by research role](research-record/timeline.md), a [mathematical guide](research-record/mathematical-guide.md), dated referee reports, alternative proofs and search programs.

## The finite-colour argument

The proof uses the common weighted average from Leng's two-colour result. For arbitrary finite colourings the main task is to understand the extra correlations that survive after the pair estimates. The standalone proof combines the two characteristics in several steps and omits the separate three-colour and inverse-theorem applications. Its section numbers differ from those in the full manuscript.

The argument works with densities in a probability space. Section 8 uses the whole partition. When the phase vectors for positions 2 and 3 fall in the same small box, the conditional probability that those two positions both have colour $a$ is positive simultaneously for every locally possible colour $a$. Position 1 must have one of those colours. A single positive-density set gives no such guarantee. Section 1 gives the middle-third example.

| Standalone sections | Main step |
| --- | --- |
| 2–4 | Construct a weighted joining and the least factor satisfying a relative mixing estimate. |
| 5–7 | Use the crossing argument for Rokhlin's problem to describe conditional triple correlations by matched phase lines. |
| 8 | Show that avoidance forces a match between distinct labels on a finite list. |
| 9–14 | Classify the linear relations needed when multiplication is respected up to factors in a finite set, assuming a scalar result in positive characteristic. |
| 15–16 | Construct the action on labels and use its arithmetic to exclude the required matches. |
| 17–18 | Prove the remaining scalar result by comparing field degrees, then deduce the claim for integer colourings. |

The standalone version constructs the least factor by intersection in Section 4 and uses four conditional expectations in Section 6. Its arithmetic argument has several differences from the longer manuscript.

- Section 2 includes the pair cancellation and factor arguments, with forward references to the arithmetic estimates. Section 10 proves a scale comparison using Bessel’s inequality for divisibility indicators. It treats scalar twists and atoms of group-valued multiplicative maps together.
- Proposition 11.2 allows the additive errors to take a bounded number of values, with no bound on their magnitude. Lemma 11.5 separates the dependence of compact group coordinates on the continuous parameters by a single logarithmic flow. In Section 12 the hypothesis bounds the number of possible vectors of errors jointly across all levels.
- Section 13 compares the joint law of multiplicative values on linear forms with independent samples after removing local factors. Lemma 13.2 applies when every fixed prime eventually acts trivially.
- Section 14 uses the least submodule modulo which the first orbit is finite. A cocycle argument shows it is finitely generated, and Nakayama’s lemma makes it zero.
- Section 17 uses separable closures, differentials and an incidence argument in the rational projective plane. It avoids the algebraic group configuration used in the longer manuscript. The two arguments for the scalar problem have the same final objective of comparing field degrees at two large primes.

The corresponding route through the full manuscript is as follows.

1. Sections 4–9 give the pair estimates, the tower of factors and a conditional inverse theorem. Theorem 9.1 describes triple correlations by matched phase lines on an extension.
2. Sections 26–27 refine the description on ergodic components. If the monochromatic probability were zero, two different entries on a finite list of phase lines would have to match in a specified region.
3. Sections 28–34 use the arithmetic from the middle sections to control how the labels move. Corollary 34.2 reduces the problem to excluding elements of finite order in the groups of matched lines.
4. [Section 36](sections/torsionreduction.tex) reduces that issue to a scalar equation in each positive characteristic. [Section 37](sections/sensors.tex) treats that equation using linear forms, multidimensional Szemerédi and an [algebraic group configuration](sections/slopes.tex). The proof ends with a comparison of field degrees at two different large primes.

## The three-colour argument

In a hypothetical avoiding system, the expected number of equal pairs per triple is at most one. Leng's common weighted average gives a lower bound of one for three colours. Equality forces balance and rules out rainbow triples in that limit. The argument uses the resulting restriction on all three positions.

1. Sections 1–3 review the literature and derive the inverse theorem for perfect correlation. The four rational rotations in Lemma 2.3 are used again in the contradiction.
2. Sections 4–7 prove the weighted estimate, the consequences of equality, and their extensions to a tower of factors.
3. Sections 8–9 construct a common family of orthogonal phase lines for conditional triple correlations. Theorem 9.1 uses extensions of the original system. The two conditioning arguments for the crossing of two arrays are important points to check.
4. Sections 10–12 treat a closure property of events, classify the needed colour constraints on compact group cosets, and obtain the contradiction. The finite and infinite groups require different arguments.

Sections 4–5 and 7–9 share the methods of Sections 2–6 of the standalone finite-colour draft, including the operator argument at a crossing. The equality case in Section 6 is specific to three colours. With four colours the lower bound for the expected number of equal pairs drops to $3/4$. The separate three-colour proof avoids the arithmetic of projective actions, lifting and positive characteristic in Sections 9–17 of the standalone draft.

## Further results and limitations

The full notes separate three questions.

- **Recurrence.** The extension of recurrence to every positive-measure set in an arbitrary action is false. Section 1 gives the solenoid example and explains the relevant finite-cover condition.
- **More colours.** Sections 13–24 treat structured actions, including affine actions on connected compact metrizable abelian groups with Haar probability. An action by scalars on the dual of a vector space is treated separately in Section 14. The later argument for general systems also applies to disconnected groups.
- **Inverse theorems.** Section 25 gives a counterexample to ordinary convergence of the general correlation, and a candidate minimal characteristic factor with proof for connected affine Haar actions. Section 26 refines the conditional description of Theorem 9.1 by ergodic component. [Theorem 46.1](sections/suspension.tex) gives a shift over a rotation on which the ordinary limit exists and detects every nonzero test in each position. Finite sets of solenoid points on any relative power, even with equivariance restricted to a finite-index subgroup after deleting primes of summable reciprocal, see only the base rotation. Sections 47–48 below give an inverse theorem on the original fibres. Classification of the possible actions on these fibres remains open in general.

Section 1 discusses [Leng](https://arxiv.org/abs/2609.34676), [Wesley](https://arxiv.org/abs/2609.39063), [Frantzikinakis, Klurman and Moreira on pairs](https://arxiv.org/abs/2309.10636) and [generalized pairs](https://arxiv.org/abs/2407.08360), and [Frantzikinakis and Mountakis](https://arxiv.org/abs/2508.09778). The full [bibliography](sections/references.tex) also identifies the work on Rokhlin's problem used for the operator argument.

## An inverse theorem for the ordinary average

These proposed results apply to the uniform triangle $1\le n<m\le N$. They do not require convergence of its scalar average. Take the base $B$ of Section 7, or any base satisfying its relative mixing estimates.

- [Theorem 47.1](sections/descent.tex) gives orthogonal functions on the original fibres. Each is a normalized sum of a finite multiset of phases. The proof compares two independent copies of the extension over the same original point. If the mean absolute conditional error is at least $\delta$ in the limit superior for tests bounded by one, a multiset of size at most $4/\delta^2$ detects each test on a set of base measure at least $\delta/2$.
- [Theorem 48.1](sections/actual.tex) uses a second sated extension to pass from a match in a limiting joining to an equation at the sampled integer times. The contribution from conditional products strictly between zero and one in modulus on the auxiliary phase list tends to zero.
- Proposition 48.2 gives a countable group of phase monomials on each fibre, with a compact group permuting the copies of each projected line. Lemma 48.3 shows that, on any fixed finite list of blocks, two contributing triples sharing a single block must agree except on a vanishing set of samples. Theorem 48.4 gives the least factor in each position for ordinary conditional mean-square error. It uses just the occurrence frequencies of the equations.

## The ordinary factor when the pair averages mix

The hypothesis here is $M(X\mid\mathbf 0)$ in Section 7. It holds, for example, if every centred test has zero spectral mass on every coset of the pretentious characters.

- [Sections 49](sections/ordinary-linear.tex) and [50](sections/ordinary-projective.tex) give the arithmetic of finite errors and projective actions under ordinary averaging. [Sections 51](sections/ordinary-transport.tex) and [52](sections/ordinary-torsion.tex) allow a compact kernel and torsion in the group of labels. These sections concern actual equations under the stated no-atom conditions.
- [Theorem 53.1](sections/homogeneous.tex) identifies the smallest factor for ordinary scalar mean-square error in each position. It is generated by sums over finite lists of unit complex numbers on the original system. Up to a common scalar, the lists transform by raising to the $q^2$ power at integer times in a finite-index subgroup of the rationals supported outside a set of primes with finite reciprocal sum. Distinct entries must have ratios of infinite order. An absolute error of $\delta$ for tests bounded by one requires lists of size at most $\delta^{-2}$. Theorem 53.3 describes the absence of cancellation in the equation test for this case.
- [Theorem 54.1](sections/ordinaryconv.tex) gives convergence of the ordinary scalar average and all mixed moments under the same hypothesis. Functions of the two ratios in finite quotients suffice for approximation. Proposition 54.2 realizes finite collections of the generators in finite quotients of powers of a solenoid for a subgroup of times. Corollary 54.3 gives an entropy bound. A nonzero error forces $h(T_p)\ge 2\log p$ for all primes outside a set of finite reciprocal sum.
- [Theorem 55.1](sections/localtests.tex) identifies what is detected by testing the signed limit with one fixed finite quotient and finitely many valuations and unit residues of the two ratios.
- [Theorem 57.1](sections/ordinary-affine.tex) describes the entire ordinary factor under the pair mixing hypothesis as a quotient of a connected compact abelian group by a compact group of affine symmetries. Proposition 57.2 gives the exact formula for a single triple of character averages, up to a set of slopes of vanishing probability. Example 57.3 gives a mixing action with a uniform scalar limiting law on the unit interval.

## Ordinary averages over a moving base

[Theorem 56.1](sections/sparsebase.tex) treats systems with the relative pair estimates over a base on which almost every point has finite orbit under the primes outside some set of finite reciprocal sum. That exceptional set may depend on the point.

- The ordinary scalar average and all its moments converge. The two least factors, for scalar and conditional mean-square errors, are described by lists on individual components.
- For the scalar factor one countable family of homomorphisms into finite groups suffices across all components. For the conditional factor the choice of homomorphisms is made separately on each component. Example 56.3 shows that the factors can differ even on a system with an invariant base. The example uses a random sign at each odd prime.

## Signed limits and norm convergence

- [Theorem 58.1](sections/ordinary-signed.tex) gives an absolutely convergent series for the ordinary signed limit when $M(X\mid\mathbf 0)$ holds. It tests for vanishing against all partners by summing coefficients against explicit rows of a matrix. Theorem 58.2 groups the columns into finite classes to identify the smallest sufficient factor. Example 58.3 gives a mixing system where that factor is the whole space and some nonzero functions still give zero signed limit against every pair of partners.
- [Section 59](sections/four.tex) uses the crossing argument with four positions obtained from two independent parameter pairs. [Theorem 60.1](sections/movingatom.tex) lets the target of an equation between two transported labels change with the averaging scale.
- [Theorem 61.1](sections/ordnorm.tex) gives strong $L^2$ convergence of the average of $T_{P_j/P_i}g\,T_{P_k/P_i}h$ over the triangle for each choice of anchor $i$. It applies under the hypotheses of Theorem 56.1, including $M(X\mid\mathbf 0)$. The estimate for projecting the two inputs onto the scalar mean-square factor is uniform over all weights of modulus at most one. The end of Section 61 also treats the scalar laws when sampling uniformly from primitive triples, or from all triples, ordered by hypotenuse.

## Label equations over arbitrary bases

For the ordinary average, the equation of Section 48 adds three labels after transporting them to one fibre. **Alignment** means that after dividing by the squares of the three times, the two leg labels agree and the third is their negative. When the label group can have torsion we use the identities with denominators cleared. The results below assume the pair estimates on nonzero labels.

- [Theorem 62.1](sections/ordinary-tight.tex) treats arbitrary rational linear cocycles, including countably infinite rank. Outside a set of vanishing probability, an unaligned solution requires all three normalized labels to escape every fixed finite list. Proposition 62.4 gives an inverse test when all the normalized labels are tight at the leg ratio.
- [Section 63](sections/compact-pair.tex) constructs a limiting table of equations and an invariant marking of a pair of base points. [Theorem 64.1](sections/matrix-cocycle.tex) treats finite-dimensional matrix cocycles when the limiting operator for the leg pair is compact. [Sections 65](sections/relative-pair.tex) and [66](sections/quasi-pair.tex) give relative and spectral variants. [Theorem 67.1](sections/matrix-gap.tex) only needs a gap at the trivial character after allowing a specified invariant factor.
- [Theorem 71.1](sections/abelian-base.tex) places **no spectral restriction on the base**. Here the group acting on the countable abelian labels must be abelian modulo a normal subgroup with finite label orbits. Under these hypotheses the equations align, and solutions involving a nonzero label of finite order have vanishing probability.
- The last result uses [uniform estimates for the leg ratio](sections/spectral-uniform.tex) and [a local character argument](sections/local-lift.tex) to approximate a cocycle by a single map whose multiplicative errors take only finitely many values. The two ratios to the hypotenuse have a common additional displacement that may depend on the scale and base point. [Theorem 70.1](sections/defect-target.tex) absorbs this displacement into a target that can change at every scale.

- [Theorem 72.1](sections/pair-test.tex) gives a test using pairs alone for conditional mean square on affine extensions covered by Theorem 71.1 over an ergodic base. It treats mixed torsion in the dual group. For a torsion-free dual, one only tests whether a normalized label returns to some fixed label with positive upper probability at the ratio $P_1/P_3$. Example 72.4 shows that individual vanishing can occur even when the least sufficient factor is the whole system.
- [Theorem 73.1](sections/drift-test.tex) gives a spectral test for affine extensions by connected groups with possibly varying duals. Its full conclusion assumes alignment. Even without that assumption it describes all contributions with a tight input. Only the primes congruent to 3 modulo 4 enter the scale-dependent phase in the test. Proposition 73.2 bounds the conditional mean square by a single pair average, after removal of the term with all inputs outside the tight subspace.

- [Theorem 78.1](sections/matrix-arbitrary.tex) removes the spectral hypothesis on the base in the finite-dimensional case. It applies to arbitrary matrix cocycles over a countable field under the pair estimates. In characteristic zero the equations align. In positive characteristic solutions with a nonzero input have vanishing probability.
- The proof uses [Euler variables for the leg ratio](sections/euler-lifts.tex), [the quotient by vertical symmetries](sections/vertical-quotient.tex), [uniform spectral control](sections/uniform-lifts.tex) and [a central correction](sections/central-marks.tex). Corollary 78.4 gives the full spectral test of Theorem 73.1 for connected affine fibres of finite rational rank and for unions of invariant subbundles of finite rank.

Corollary 78.3 shows that any failure in arbitrary rank forces an infinite-dimensional space of relations in the limiting table. The new [Theorem 102.2](sections/ordinary-all-labels.tex) proposes to exclude such a failure using the phase argument below.

### A quadratic characteristic factor for arbitrary actions

First form $B=\mathsf C(X\mid\mathbf 0)$ using only the leg ratios $r=2mn/(m^2-n^2)$ in [Section 7](sections/tower.tex). One may also use any base satisfying the two relative pair estimates there. Next form $Z=Z_2(X\mid B)$ using the quadratic power test. For $P=(2mn,m^2-n^2,m^2+n^2)$ and bounded $f_i$, the proposed [Theorem 101.1](sections/ordinary-characteristic.tex) gives

$$
\lim_{N\to\infty}\mathbb E_{1\le n<m\le N}
\left\|\mathbb E\left(\prod_i T_{P_i}f_i-
\prod_i T_{P_i}\mathbb E(f_i\mid Z)\,\middle|\,B\right)\right\|_2^2=0.
$$

The error therefore also vanishes in the scalar average with arbitrary bounded parameter weights. The signed average itself can fail to converge. The drift test of Section 82 describes which functions on $Z$ contribute. This is a separate question from identifying a sufficient factor.

[Theorem 84.2](sections/universal-power.tex) treats the six mixed terms in the expansion into projections and remainders. The new argument addresses the term with three remainders.

- [Sections 79](sections/tight-haar.tex) and [80](sections/power-criterion.tex) identify the phases that can be compared with finitely many others after taking suitable powers. Over a leg ratio $r=a/b$ in lowest terms, the comparison at order $d$ is between $(T_r F)^{b^d}$ and $G_j^{a^d}$ up to a constant on each fibre. These phases give connected compact abelian groups with Haar probability. Different positive orders are relatively independent.
- [Theorem 81.1](sections/partial-division.tex) works with arbitrary countable abelian label groups, including unbounded torsion. It adjoins fractions just to the subgroup passing the square test. If one entry of a sampled relation lies in this subgroup then, outside events of vanishing probability, all three do and their normalized images agree up to the prescribed signs.
- [Theorem 82.2](sections/orbit-test.tex) describes the active phase orbits in that subgroup by the drift test from Section 73. Corollary 82.3 gives a complete criterion for systems whose monomial groups are torsion-free and exhausted by invariant subgroups of finite rational rank, allowing permutations of the phases of a block.
- [Section 83](sections/four-power.tex) uses two independent parameter pairs with the same cutoff to cancel the drift in a four-position comparison. [Theorem 84.1](sections/universal-power.tex) defines the factors $Z_d$ by testing extensions that preserve the conditional law of the original point. Two independent copies over that point show that the projected functions live on the original system.
- [Sections 85](sections/ordinary-types.tex) and [86](sections/ordinary-type-operators.tex) classify the conditional occurrences of exact matches over the pretentious factor. [Section 87](sections/ordinary-type-return.tex) transfers the comparison to the sampled legs. [Sections 88](sections/ordinary-commutation.tex), [89](sections/ordinary-vertical-spectrum.tex) and [90](sections/ordinary-homogeneous.tex) study the operators and symmetries of the resulting configurations.
- [Sections 91](sections/prime-pairing.tex), [92](sections/relative-positions.tex) and [93](sections/centre-lift.tex) treat a free action on countable labels. They use the relative position of two independently sampled labels to find a correction by a group that is abelian modulo a finite central subgroup.
- [Sections 94](sections/euler-marks.tex), [95](sections/leg-bridge.tex) and [96](sections/leg-marks.tex) carry isomorphisms between groups of labels from limiting pairs to paths joining actual points. [Sections 97](sections/ideal-return.tex) and [98](sections/ideal-centres.tex) sort the labels by the algebraic operations that kill them. On each resulting class the action becomes free.
- [Lemma 99.1](sections/ordinary-formal-N.tex) removes torsion in the groups generated by the translates of each leg. [Theorem 100.1](sections/type-alignment.tex) uses an independent triangle to absorb displacement at the hypotenuse. It forces all three matched phases into the quadratic factor. [Section 101](sections/ordinary-characteristic.tex) descends the result to the original system.

### Testing just one function

See the [guide to the ordinary inverse theorem](ordinary-inverse.md) for the full test and its quantifiers.

- [Section 102](sections/ordinary-all-labels.tex) reduces the mixing assumptions to one estimate at the leg ratio and extends alignment to arbitrary countable abelian groups with compact ambiguity.
- [Theorem 103.2](sections/ordinary-square.tex) identifies the conditional null space and least sufficient factor by a seminorm on the original relative square. [Theorem 104.1](sections/ordinary-one.tex) gives an equivalent test using a single point. The only ratios in the two steps are the leg ratio and the first leg divided by the hypotenuse.
- [Theorem 105.1](sections/ordinary-large-phase.tex) gives three fixed quadratic phases on a common extension. If the excess over the base term has upper root mean square $\delta$, the phases match simultaneously on a set of upper probability at least $\delta^4$, with all three fibre coefficients at least $\sqrt2\,\delta/3$ in modulus.

### Cancellation in the scalar average

[Theorem 115.1](sections/scalar-tower.tex) gives a reduction when **one input** belongs to the stationary factor $B$ defined by the leg ratio. This extends [Theorem 111.1](sections/scalar-distal.tex) for the tower of relatively compact extensions of the pretentious factor. Projecting all three tests onto the pretentious factor then preserves the ordinary signed average up to an error tending to zero. For scalar mean square one uses the factor allowing countably many cosets of the pretentious characters. The individual test of [Corollary 111.2](sections/scalar-distal.tex) now applies throughout $B$, using just one ratio of two entries. For general inputs, [Corollary 115.2](sections/scalar-tower.tex) separates this spectral contribution from the term with all three inputs in the quadratic factor and centred over $B$. See the [statement and outline](ordinary-inverse.md#what-survives-integration-over-the-base).

The proof uses a [graph with nonzero contraction](sections/scalar-graphs.tex), [local distributions](sections/scalar-local.tex), [a simultaneous coupling of the slopes](sections/scalar-coupling.tex), [lifts of the local shifts](sections/scalar-shifts.tex) and [an argument with invariant tensors](sections/scalar-tensors.tex). [Sections 112](sections/scalar-kernels.tex), [113](sections/scalar-labels.tex) and [114](sections/scalar-infinite.tex) extend the tensor argument from finite-rank invariant modules to moving families by decomposing them into finite-dimensional blocks and using the counting measure on the block labels.

[Sections 116](sections/scalar-orbits.tex) and [117](sections/scalar-return.tex) use this cancellation to descend the quadratic test to a relative square over the spectral factor alone. The resulting scalar bound is one-sided. [Theorem 118.1](sections/scalar-affine.tex) gives an exact criterion on a class of affine systems. In [Proposition 119.1](sections/scalar-example.tex) the return seminorm is one and the conditional product has modulus one for every sample, yet the scalar mean square vanishes against all partners. The [guide](ordinary-inverse.md#a-concrete-obstruction-to-the-scalar-converse) explains this obstruction.

These proposed inverse results are undergoing internal checks. The finite-colour argument uses the earlier weighted construction and is independent of these sections.

## Inverse results for the weighted average

These proposed results concern the successive weights of Section 5. The order of the slots is $2mn,m^2-n^2,m^2+n^2$.

1. [Theorem 38.1](sections/intrinsic.tex) gives a two-way criterion on the relative square and a minimal factor for the conditional mean-square error.
2. [Section 39](sections/splitting.tex) realizes that factor in an affine system on an increasing join of finite extensions. The argument includes a criterion for the translation part to be a coboundary.
3. [Theorem 40.1](sections/signed.tex) describes the minimal factors for the scalar average by equivariant finite sets of solenoid points on the original system. The last two slots allow weights from the exact spectral factor on the corresponding finite extensions. Corollary 40.2 gives a second deduction of the weighted colouring result with an explicit Ramsey bound.
   - Theorem 40.3 expands the scalar limit as an absolutely convergent series. If an event of measure $a$ has weighted triple probability at most $a^3-\delta$ in an ergodic system, Corollary 40.4 detects this by a square-dilation coordinate on a finite extension of degree at most $a^3(1-a)^3/\delta^2$. Proposition 40.5 shows the exponent of $\delta$ is optimal for this type of witness.
   - Proposition 40.6 shows that realizing all the exact lines of Theorem 9.1 simultaneously may require nonatomic fibres. The examples use products of solenoids modulo sign.
4. [Section 41](sections/convergence.tex) proves successive convergence of the average and all scalar moments, and identifies minimal factors for the scalar mean-square error in ergodic systems.
5. [Section 42](sections/multiplicity.tex) reduces the infimum of the weighted monochromatic probability to an optimization on the circle. It gives the sharp value $1/4$ for two colours and bounds the three-colour infimum strictly above $1/25$ and at most $2/35$.

## Density and extremal sets

[Section 43](sections/density.tex) uses the formula from Sections 38–41 for just one colour. These proposed results have the same provisional status as the inverse theorem.

- Theorem 43.1 gives the sharp lower bound $\max(3a-1,0)^2/4$ for the weighted probability that all three entries lie in a given event of measure $a$. The proof applies [Christ and Iliopoulou's rearrangement inequality](https://arxiv.org/abs/1808.08368) on a compact connected abelian group and then Jensen's inequality. Above $1/3$ the ordinary triangular average also has positive limit inferior.
- Theorem 43.2 describes extremal and near-extremal events using a factor of the square-dilation action on the solenoid, modulo sign. Proposition 43.3 explains why a finite family of avoiding events cannot cover a system.
- Corollary 43.4 gives the asymptotic maximum size of a triple-free subset of a multiplicative Følner set. It also gives the limiting pattern statistics of all near-maximizers. For each fixed finite list of multipliers $r$, their joint membership indicators converge in distribution to the indicators of $r^2\theta$ modulo one in the middle third of the circle, for a common uniform $\theta$.
- Corollary 43.5 gives a single finite average, depending only on the allowed error and a slope cutoff, which works for every system and event.

## Partial colourings

[Section 44](sections/partial.tex) asks how much of a multiplicative Følner set can be coloured with $k$ colours while avoiding every monochromatic Pythagorean triple. Theorem 44.1 identifies the limiting maximum proportion with the supremum of the measure of a union of $k$ open sum-free sets on the circle. This is another consequence of the proposed weighted inverse theorem.

- Proposition 44.2 bounds the missing fraction using ordinary and modular Schur numbers. The additional asymptotic estimate uses [Korsky's preprint](https://hexagonmath.org/pdf/2612.08575v1).
- Proposition 44.3 allows some monochromatic triples. Corollary 44.4 improves the bounds for the weighted monochromatic probability for many colours. Examples for four and five colours give upper bounds $1/76$ and $1/589$.
- [Section 45](sections/central.tex) treats partial colourings with a class of density $1/3$. With three colours and this constraint, the maximum covered proportion is $13/15$. The proof uses Hu's theorem and [Tran's stability theorem](https://arxiv.org/abs/1705.02584). The optimal proportion without the constraint is left open.
- Corollary 45.5 shows that maximizing each successive class in order gives measures $1/3, 1/3, 1/6, 1/12,\ldots$ and describes the choices at every step. In particular, maximizing the first two classes individually leaves a smaller total of $5/6$ for the first three.

## Three squares in arithmetic progression

The [seven-page note on matching translates](matching-translates.pdf) ([source](matching-translates.tex)) bypasses the return problem for the dilation factors. It suffices to match the two translates within each row, which lets one colour the additive base by the possible supports of one conditional distribution. Theorem 2.1 proves this under the additive pair test over the first kernel factor. Proposition 3.1 gives a second-step example where the successive lower mean vanishes but the successive upper mean stays positive. Theorem 5.1 proves positive upper mean for a class of moving eigencharacters. This covers any finite family of the two types of local drift, even for arbitrary measurable colourings. Horizontal matches on the general additive tower remain open.

The [seven-page paper on conditional overlaps](conditional-overlaps.pdf) ([source](conditional-overlaps.tex)) describes the alternative of matching opposite corners. Theorem 3.1 allows translations to move the base if its spectrum lies in $E_1$ and the rescaled colour probabilities admit a finite approximation in individual fibres at one fixed tolerance. Section 5 shows that the complete law of one coupling, even together with stationarity, does not suffice to remove the approximation hypothesis for these diagonal matches.

The [21-page relative mixing draft](relative-poles.pdf) ([source](relative-poles.tex)) proposes that a single relative pair test suffices for all orders at rational functions with only simple rational poles. Corollary 11.1 gives the [four-term factor theorem](affine-four.pdf) on any affine system over the additive factor obtained by iterating the kernel construction. It also gives mutual conditional independence for the dilation factors at distinct centres. The simultaneous return step over the resulting base remains open.

The [five-page affine argument](affine-four.pdf) ([source](affine-four.tex)) gives a proposed characteristic factor for the four terms under an additive mixing hypothesis. Theorem 4.2 gives simultaneous recurrence for a positive-measure set when translations fix the base pointwise. Corollary 5.1 then controls the endpoint quotient and, for simultaneous signs, the product. It remains open whether for general colourings the additive invariant factor alone suffices.

The [nine-page paper on higher mixing](rational-mixing.pdf) ([source](rational-mixing.tex)) proposes an inverse theorem at the first order where mixing fails for a countable abelian action. The partners can come from extensions. Theorem 1.1 applies it to additive actions at arbitrary finite lists of rational functions with rational poles. The hypothesis excludes spectral mass on any individual coset of $E_1$ for centred functions.

The [ten-page algebraic paper](rational-fields.pdf) ([source](rational-fields.tex)) proposes a criterion for exact equations over fields of arbitrary characteristic at rational slopes. Theorem 1.1 treats additive characters at rational functions with rational poles. The proof compares prime factors of field degrees. Theorem 5.1 and Corollary 6.2 treat actions on abelian groups with an application to the inverse argument. The condition on all words is necessary in general.

The [ten-page note on rational slopes](hyperbola.pdf) ([source](hyperbola.tex)) treats an affine four-term problem arising from the endpoint ratio. Theorems 1.1 and 3.1 give cancellation criteria for additive characters at rational functions with rational poles. Theorem 4.3 gives all six pair laws, and Proposition 5.1 combines them under a hypothesis on the colouring. Theorem 6.1 gives a tower of characteristic factors for additive progressions sampled at a single slope. The general four-term recurrence problem remains open.

The [separate note](squares.pdf) asks whether positive upper density along a multiplicative Følner sequence forces a nonconstant solution of $x^2+y^2=2z^2$. **The unrestricted question remains unresolved here.** The note is independent of the proposed finite-colour proof.

- [Theorem 2.6](squares/fifths.tex) gives the unconditional sufficient bound $a>3/5-1/82800$. Near density $3/5$, Lemma 2.5 forces most strings of five consecutive translates by powers of $31/25$ to have exactly three visits when all four intersections are small. A finite constraint on [138 progressions](checks/square_cover.txt) rules out this pattern at enough points to give the strict improvement.
- [Theorem 2.4](squares/fifths.tex) proves that density strictly above $3/5$ suffices using four triples. This is sharp for their four families of dilates. The proof includes a [finite certificate](checks/square_fifths.txt) with a [checker using exact arithmetic](checks/square_fifths.py). Theorem 2.3 gives the shorter bound $5/8$ by hand using the same four triples.
- Sections 3 and 4 include prime support criteria, finite checks for multiplicative colourings with values in the cyclic groups of orders two and three, and an exact identity theorem for arbitrary abelian group targets. [Proposition 3.5](squares/twomaps.tex) gives identical multisets of prime labels in the three terms whenever there are at most two labels on the eligible primes up to 1600.
- [Theorem 3.6 and Proposition 3.7](squares/signfreq.tex) give the sufficient bound $a\ge4/9$ if membership depends only on the primes of odd valuation. The general estimate measures how well the event can be approximated by a function invariant under squares. For two colours depending only on primes of odd valuation, one of [262 triples](checks/square_frequency.txt) is monochromatic for a set of common multipliers of upper density at least $1/10$.
- [Theorem 3.8](squares/energy.tex) gives sufficient density $a\ge4/7$ under invariance by cubes and $a>1/2$ under invariance by $13^4$ alone. For two colours invariant by all cubes or all fourth powers, one triple is monochromatic for a set of common multipliers of upper density at least $1/16$ or $2/49$, respectively. These estimates use [80 progressions](checks/square_cube_energy.txt) for cubes and [98 progressions](checks/square_fourth_energy.txt) for fourth powers.
- [Theorem 3.9](squares/fifth-power.tex) gives sufficient density $a\ge 59/100$ when membership is unchanged by multiplication by the fifth powers of [22 specified primes](checks/square_fifth_energy.txt). Under that invariance, for any two colours there is a row with monochromatic probability at least $(\sqrt5-1)/1600$.
- [Theorem 5.1](squares/analytic.tex) proves recurrence at all positive densities under either of two spectral assumptions. One allows arbitrary behaviour at primes congruent to 3 and 5 modulo 8. A second uses a degree-eight parametrization and an extra approximation assumption only at primes congruent to 1 modulo 8.
- [Theorem 6.1](squares/affine.tex) gives recurrence for affine extensions by square dilations over systems satisfying either hypothesis.
- [Theorem 7.1](squares/sieve.tex) allows some aperiodic spectrum. It uses a sieve for several real quadratic forms and Gaussian rotations to leave the middle term unrestricted.
- [Section 8](squares/exceptional.tex) gives a countable list of possible exceptional joint eigenvalues for each fixed finite grouping of the split primes. An avoiding event of measure $a$ must put at least $a^2/2$ of its spectral mass on this list. For rotations on the circle, recurrence holds outside at most countably many choices of the vector of rotation angles.
- [Section 9](squares/powers.tex) uses powers of Gaussian integers to restrict the endpoint primes and allows hypotheses along a sequence of scales. [Section 10](squares/lift.tex) gives a criterion for each of the three prime supports separately and constructs arbitrarily thin sets of primes congruent to 1 modulo 8 on which the criterion suffices.
- [Section 11](squares/brun.tex) prescribes pairwise coprime factors in all three terms and bounds the number of remaining prime factors. The latter can all come from a single arbitrarily sparse set of primes congruent to 1 modulo 8. One consequence is the $a^3$ bound if the transformations at 5 and 7 are weakly mixing and the translates of the event along the sparse set have compact closure.
- Theorems 11.7–11.9 and Proposition 11.10 give a finite exceptional list at each fixed positive density, a common characteristic factor for suitable signed averages, and a result about rescaling a flow. The finite list allows approximate agreement of prime transformations within each class of a prescribed grouping on successive blocks in the sparse set. At density $a\ge\alpha$ it has size at most $768 b^2\alpha^{-6}$, where $b$ bounds the number of possible arrays of prime counts. A larger finite list captures at least $a^2/6$ of the spectral mass of any avoiding indicator.
- [Section 12](squares/tail.tex) gives reductions using weak limits of translates and their products, including an application of the companion note.
- [Theorem 13.1](squares/normalized.tex) proves recurrence for square dilations with a base-dependent permutation of Fourier labels, if removing the dilation gives spectrum pretentious on the primes $1,7\bmod8$. It also treats certain translations. [Theorem 14.1](squares/normalized-affine.tex) gives an additional criterion for translations.
- [Theorem 15.1](squares/affine-obstruction.tex) finds a necessary condition for failure in the general affine case under the normalized spectral hypothesis. On a positive-measure part of the bundle of nonzero labels, a measurable function must change by $\log q$ or $v_p(q)$ under time $q$.
- [Proposition 16.1](squares/prime-height.tex) gives explicit systems with a prime valuation for which recurrence is equivalent to simultaneous congruences on the product $xy/z^2$ as $x/z,y/z$ approach one. Proposition 16.2 settles one sign constraint using three rationals with pairwise square means.
- [Theorem 17.3](squares/real-height.tex) handles a real height with additive translations whose values after subtracting a logarithm admit a bounded number of unit balls on each of infinitely many auxiliary blocks. The centres may grow without bound.
- [Theorem 18.1](squares/height-cocycle.tex) proves a mean-square inverse result for solenoid-valued cocycles over the real height. [Theorem 20.1](squares/height-products.tex) allows a moving test on another probability base under a rigidity hypothesis. The latter conclusion detects a transfer on an invariant domain, initially in a quotient of the solenoid.
- [Theorems 19.1](squares/height-application.tex) and [21.1](squares/height-product-application.tex) give recurrence on suspensions of shifts under compactness of the normalized affine translations on sparse auxiliary primes. In the second result the base maps at those primes must approach the identity strongly.
- [Theorem 22.1](squares/compact-triangle.tex) treats simultaneous compact conditions on $xy/z^2$ that reduce to one sign on the endpoint primes in suitable sparse blocks, after subtracting a continuous homomorphism. It leaves general simultaneous congruences open.
- [Theorem 23.1 and Corollary 23.3](squares/log-drift.tex) allow scalar real translations with logarithmic growth in quadratic mean on the relevant primes. Under this growth assumption, a bounded displacement on an open sector forces a constant multiple of the logarithm on those primes.
- [Theorem 24.1](squares/drift-scales.tex) allows any fixed power of $\log p$ and some faster growth. The main estimate compares the distance from logarithms at two different prime cutoffs. It uses divisibility tests on a growing set of primes.
- [Proposition 25.1](squares/quadratic-supports.tex) prescribes a quadratic residue condition at all endpoint primes and independently another one at all middle primes. A variant confines the endpoint primes to those at which 2, 3 and 5 are squares and the middle primes to those at which $-1$ and 3 are squares. The three terms have bounded total prime multiplicity.
- [Theorem 26.1](squares/real-unrestricted.tex) removes **all growth restrictions** on the scalar homomorphism $g$ in the real suspension of Section 17. Bounded displacement on any open slope interval forces $g$ to agree with a multiple of the logarithm on every eligible prime. The proof uses two upper sieves to compare scales before applying Theorem 24.1.
- [Theorem 27.2](squares/generic-endpoint-primes.tex) gives simultaneous returns to the identity for a dense $G_\delta$ of changes to an action on an arbitrarily sparse sequence of endpoint primes. For compact abelian rotations, independent Haar changes on these primes give equidistribution of the two ratios almost surely.
- [Theorem 28.1](squares/real-vectors.tex) and [Corollary 31.1](squares/real-vector-clipped.tex) give recurrence with one unrestricted real direction and a truncated approximation by logarithms in the others. The proof uses [conditional upper sieves](squares/real-vector-growth.tex) and [tests on prescribed residue classes](squares/real-vector-dual.tex).
- [Theorem 32.1](squares/height-bridge.tex) identifies the obstruction to weak cancellation along all sequences approaching almost every individual slope on the real height. [Theorem 33.1](squares/height-bridge-application.tex) gives recurrence for every measurable translation in the scalar solenoid suspension of Section 19. Additional vector directions are allowed under the criterion of Section 31.
- [Theorem 34.1](squares/height-flow.tex) gives recurrence with arbitrary measurable translations for finite-dimensional moving labels over a real flow, assuming a growth bound on the exterior square. This permits one arbitrarily fast direction.
- [Theorem 35.1](squares/height-local-samples.tex) also allows all prime unit rotations and compact valuation rotations. It uses [an inverse theorem on the product of local groups](squares/height-local-inverse.tex) and [the remaining phase on the compact group](squares/height-local-application.tex). The noncompact prime-height case of Section 16 remains open.
- [Theorem 38.1](squares/real-vector-convex.tex) gives simultaneous escape for vectors under a one-sided condition on endpoint primes. For example, the ratios to the logarithm can be constant separately on the classes 1 and 7 modulo 8, with arbitrary values on the class 5 modulo 8.
- [Theorem 39.1](squares/density-inverse.tex) gives a necessary approximation by logarithms for scalar displacements that are tight in probability. [Theorem 40.1](squares/real-vector-middle.tex) gives simultaneous escape for any number of homomorphisms with arbitrary values on primes 5 modulo 8, if all but one have this approximation at the endpoint primes and each has a nonlogarithmic witness outside the prescribed prime set.
- [Theorem 41.1](squares/real-vector-endpoint.tex) uses Gaussian rotations and angular intervals to exclude bounded displacements in another class. [Theorem 42.1](squares/real-vector-windows.tex) permits endpoint residuals growing more slowly than every positive power of the logarithm outside a set of primes with finite reciprocal sum in all but one tested direction.
- [Theorem 44.1](squares/three-large-primes.tex) finds a positive proportion of inputs for which the product of the three largest prime factors, one from each form, exceeds $X^{2+\delta}$ at scale $X=N^2$. [Theorem 45.1](squares/real-vector-profiles.tex) uses two large endpoint primes and Gaussian rotations. It gives simultaneous escape for a finite list of nonlogarithmic translations under a monotone or piecewise polynomial approximation hypothesis only on primes $1,7\bmod8$ in $(\sqrt X,X]$ at arbitrarily large common scales. The polynomial lists can vary by residue modulo $q=X^{o(1)}$. There is no restriction on primes $5\bmod8$.

## Commuting transformations

The [companion note](layouts.pdf) studies tuples of commuting transformations with pairwise independent limiting laws. Its main input is [OpenAI's work on Rokhlin's problem](https://github.com/openai/math/tree/main/preprints/Rokhlins-multiple-mixing-problem-for-one-transformation-September-23-2026). Theorem 1.2 describes an obstruction to joint independence by trace-class operators on the original space. Theorem 1.1 excludes it when a connected group acts weakly mixingly and commutes with the tuple. Section 4 treats the ordinary Pythagorean average under extra hypotheses, and recurrence for three squares for a class of mixing real actions with possibly unbounded prime parameters.

## Reproducing the files

With GNU Make, pdfLaTeX with the packages in `main.tex`, and Python 3.8 or later, run

```sh
make -j2 all check
```

The Python checks verify the rotation offsets and test the prime descent construction up to one million. The checks for squares verify [a finite list for signs](checks/square_signs.py), [two integer identities](checks/square_diagonal.py), [the rectangle inequality](checks/square_rectangle.py), and [the sharper density bound](checks/square_fifths.py). They also test [local prescriptions](checks/square_local.py) at 123 primes.

Run `make check-cover` with a C++17 compiler for the [18,967-node verification](checks/square_cover.cpp) of Theorem 2.6. The [array check](checks/square_fifths.py) for Lemma 2.5 runs under `make check`.

Run `make check-frequency` to check the weighted sign bound of Proposition 3.7 with the [C++ verifier](checks/square_frequency.cpp). This check uses `__builtin_parityll`.

Run `make check-energy` for the [integer verification](checks/square_energy.cpp) of the three finite Fourier inequalities in Theorems 3.8 and 3.9. This uses a C++17 compiler supporting `__builtin_popcount`. The three searches visit 229,339,178, 195,834,229 and 172,435,375 partial assignments.

Run `make check-thirds` with a C++17 compiler supporting `__builtin_popcountll` to check Proposition 3.4 of the squares note. The [verifier](checks/square_thirds.cpp) uses [425 triples on 50 primes](checks/square_thirds.txt) and visits 340,027,479 partial assignments. Run `make check-two-maps` for the [two-label verification](checks/square_two_maps.cpp) of Proposition 3.5. These programs check particular arithmetic steps only. All arguments, including the measure-theoretic ones, require mathematical review.
