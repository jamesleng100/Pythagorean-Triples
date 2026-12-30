# Simplification and inverse-theorem notes

Work by the simplification research role on 30 December 2026, UTC. These are research drafts for the ordinary averages. They use the stated analytic and arithmetic results of the main manuscript. Independent checks of the latest deductions are still needed.

| UTC | Files | Result or check |
| --- | --- | --- |
| 02:17–02:32 | `predecessors.md`, `review.md` | Indexed the earlier contributions with uncertainty indicated and checked the ordinary tightness dichotomy and the affine consequence. |
| 02:22–02:43 | `moving-difference.tex`, `splitting.tex` | Replaced the moving difference construction by a collision argument. Gave a separate direct proof of the two-power splitting. |
| 02:25–02:38 | `unit-alignment.tex`, `mixed-powers.tex` | Proved an alignment criterion for normalized monomial transport with finite-rank coefficient groups and an extension to mixed exponents. |
| 02:40–02:50 | `compact-pair.tex`, `matrix-cocycle.tex` | Derived finite-defect control from an invariant marking of the leg pair when the corresponding operator is compact. Treated arbitrary finite-dimensional matrix transport by a Hilbert-space argument. |
| 02:50–03:00 | `relative-pair.tex`, `quasi-pair.tex`, `matrix-gap.tex` | Removed compactness on an invariant factor, then replaced compactness on the complement by a spectral gap. |
| 03:02–03:07 | `spectral-uniform.tex` | Proved a uniform transfer result for sampled ratios with cancelling prime drifts. Obtained measurable approximate dual phases for a marked abelian cocycle. The lead researcher's local correction and moving-target arithmetic use this result. |
| 03:08–03:12 | `euler-lifts.tex` | Proved a unitary criterion for pretentious spectrum using normalized local coordinates, convolution of independent leg shifts, and a bound on the measure of the frequency sets where a prime sum is small. |
| 03:12–03:14 | `vertical-quotient.tex` | Constructed a countable bundle over the pretentious factor on which invariant marks give unique lifts of the Euler shifts. This controls arbitrary countable discrete cocycles modulo their vertical symmetries. |
| 03:14–03:19 | `uniform-lifts.tex`, `central-marks.tex` | Proved a uniform version for varying representations and compressed central twists to rank one. Tensoring with the conjugate gives exact lifts. This yields a finite-defect correction in the central group even when characters of that group do not extend to the ambient group. |
| 03:19–03:22 | `matrix-arbitrary.tex` | Combined the previous results to remove restrictions on the base of a finite-dimensional matrix cocycle. In infinite dimension a failure requires an infinite-dimensional limiting relation. |

## Integration

A local three-pass build at 03:21 UTC gave 297 pages without warnings when adding the last five files above to the current `main.tex` in the order

1. `euler-lifts.tex`
2. `vertical-quotient.tex`
3. `uniform-lifts.tex`
4. `central-marks.tex`
5. `matrix-arbitrary.tex`

These five files follow the section on abelian quotients over arbitrary bases. The argument needs the earlier statements on the leg multiplier, the uniform time distributions, the local correction, and the moving hypotenuse. The compact and spectral-gap cases give shorter alternative proofs under extra assumptions. Any use of the last theorem also requires checking the no-atom hypothesis for the original, unnormalized labels.

In general the group of invertible maps of a countably infinite-dimensional space over a countable field is uncountable. The argument with countable frame codes in these notes therefore requires further work in infinite dimension. The finite-rank corollary identifies precisely one place where countability of the projected subspaces still helps.

## Arbitrary-rank follow-up

The next four additions study the ordinary sated joining without any rank restriction.

| UTC | File | Result |
| --- | --- | --- |
| 03:26–03:31 | `ordinary-types.tex` | Conditional independence of two columns over the pretentious factor of the full joining gives indicator-valued occurrence types. Their list is countable over the one-state pretentious factor and the resulting counting bundle itself has pretentious spectrum. |
| 03:31–03:36 | `ordinary-type-operators.tex` | Established the square identity after conditioning on these factors. Constructed Hilbert-space coordinates with discrete fibres, proved local compactness on each component, and obtained countably many conditional isometry classes of configurations with their full additive relation tables. |
| 03:36 | `ordinary-type-return.tex` | For a weighted event converging to matched types, the two leg types pull back to the very same type at the actual base point, up to vanishing weighted mass. |
| 03:38–03:40 | `ordinary-commutation.tex` | The leg operators indexed by Euler shifts commute with each other, their adjoints and the original time action. On the countable component bundle they act by commuting partial permutations with positive weights. |

A local three-pass build with these four files in the order shown after the matrix theorem gave 317 pages at 03:40 UTC, with no warnings. The last four files address the matching on the sated extension. The main remaining issue here is to control the original action on the full additive groups of labels inside those components. Commutation of the averaged operators alone does not imply that the individual isometries used in those averages commute.

At 03:42 UTC I added `ordinary-vertical-spectrum.tex` after the commutation section. The transition ranges disintegrate over an abelian von Neumann algebra consisting of operators that act fibrewise over the one-state pretentious factor. Almost every resulting representation has spectrum in a single coset of the pretentious characters. The argument compares polar lifts of the same Euler sum, which agree up to a scalar after this disintegration. The scalar drops out on tensoring with the conjugate representation. The three-pass build with this fifth section gave 319 pages without warnings. This is a statement about Hilbert spaces of operators and vectors. It still leaves the additive relations among phase lines to be addressed.

At 03:46–03:52 UTC I added `ordinary-homogeneous.tex`. The conditional number of configuration classes is bounded above by the reciprocal of the occurrence probability. Each component is a homogeneous space. A normalized two-step transition on that space is realized by a conjugation-invariant probability on its isometries. Using the full transition kernel before taking the image in Hilbert space proves that the typical configurations with a specified point are all isometric.

At 03:55–03:59 UTC I obtained `central-tdlc.tex`. A compactly generated totally disconnected locally compact group with a conjugation-invariant probability of full support is compact-by-free abelian. Without compact generation, the elements with relatively compact powers form an open locally elliptic characteristic subgroup with discrete torsion-free abelian quotient. The proof uses the [tidy subgroup theorem as stated by Willis in §2.1](https://doi.org/10.5802/jolt.1289), a direct rescaling argument for affine actions, and passage to the common kernel of real characters. The result applies to the subgroup generated by the support of a transitive conjugation-invariant probability on the symmetry group of a configuration. It leaves open the control of the locally elliptic kernel in arbitrary rank.

A three-pass build at 03:59 UTC gave 326 pages without warnings, with the last two files included in this order. Minor clarifications concerning closures and compact kernels were then added.


At 04:01–04:02 UTC I added `central-stages.tex`. From just the transition probabilities on the point set of one configuration and its countable relation data one recovers a nested family of locally finite graphs. Each connected piece has a canonical finite-to-one quotient onto a finite-rank lattice. The resulting torsion-free abelian quotient and its ternary operation are measurable. This pairs with the return law in the verification worker's note 26.

At 04:03–04:05 UTC I added `ordinary-component-loops.tex`. Compositions of partial maps at equal signed Euler sums produce commuting permutations on component indices at a fixed base and type. After quotienting by a countable subgroup, ordinary component transport has pretentious spectrum. The induced matching differs from the actual Euler shift by at most one fixed involution. This gives a return theorem at the actual leg times to a family of at most two orbits.

At 04:06–04:07 UTC I added `ordinary-component-drift.tex`. Conditional on the stabilizer and the active domains, comparisons of two signed triples with the same Euler sum are translations by a single element of a countable abelian group. On twisting by its dual characters, these comparisons are scalar, so the uniform Euler theorem and the local lifting argument yield a correction of finite defect on the orbit coordinates. Both leg positions after transport to a common time are controlled with tight errors.

At 04:10–04:12 UTC I added `ordinary-finite-components.tex`. The last two results imply arithmetic alignment when each selected component has finitely many labels at a base point. The number of components, the numbers of labels as the component varies, and the rank of the generated group need not be bounded. The argument constructs a finite-index translation group preserving a joint relation table and excludes fibrewise atoms by tightness for all scales and the integrated conditional mixing hypothesis. The result assumes a limiting weighted law supported on ordinary matched legs. A positive-mass failure in this setting must involve an infinite label configuration within a component.

A three-pass build with these four files after `central-tdlc.tex` produced 337 pages without warnings at 04:12 UTC. They remain research notes under review.


At 04:16–04:38 UTC I developed and wrote an extension from finite components to components with locally finite projections onto affine quotients. The proof order is `central-lcsc.tex`, then `ordinary-affine-loops.tex`, `ordinary-affine-spaces.tex`, `ordinary-affine-group.tex`, `ordinary-affine-frames.tex`, `ordinary-affine-choice.tex`, `ordinary-affine-drift.tex`, and `ordinary-affine-alignment.tex`. The research outline is in `affine-extension.md`. The group theorem uses [Cornulier and de la Harpe, §2.E](https://www.normalesup.org/~cornulier/MetricLC.pdf#page=53) and [Greenleaf, Moskowitz and Rothschild, Theorems 1.5 and 3.2](https://doi.org/10.1007/BF02392116). The key identity transports joint conditional laws of affine maps on simultaneously occurring components. Vertical loop products commute, enabling a measured abelian group of simultaneous translations. An auxiliary quotient with pretentious spectrum and compact frame coordinates supports a correction with relatively compact defect. The lattice preserving the anchored table gives the discrete arithmetic reduction. This extension includes compactly generated transitive groups. It can still lose infinitely many labels in a bounded region if the group of elements with relatively compact powers is noncompact. A three-pass local build gave 371 pages without warnings after increasing the table-of-contents width for three-digit section numbers in the temporary build only. Verification note 37 checked all eight files.


At 04:42–04:51 UTC I checked the passage from a moving target to the canonical factor in mixed torsion. The cyclic-module argument in `ordinary-formal-N.tex` derives torsion-freeness of the individual integral cyclic modules by Haar averaging over kernel corrections before any rationalization. `ordinary-formal-transfer.tex` gives a separate transfer to the old monomial group and to the power test on the labelled bundle. `ordinary-characteristic.tex` deduces the ordinary conditional characteristic theorem via two marked procedures and the alignment theorem of the lead researcher. The lead researcher subsequently included the first and third files in the manuscript, with an independent version of the transfer. The unfinished alternative in `equivariant-loop-extension.md` was superseded by the direct graph-mark construction.

At 04:52–04:55 UTC I studied the endpoint and crossed ratios for three squares and wrote `squares-hk-summary.md`. The all-primes spectral class can miss obstructions at the two real norms. At 04:55–04:59 UTC I wrote `squares-normalized.tex`. Differencing at Gaussian-prime rotations eliminates the middle label without requiring a crossed-ratio estimate. On the normalized Haar joining a single Haar point separates all dual labels. Ramsey and the affine atom argument then give recurrence for arbitrary moving normalized labels in the linear model and for translations through certain quotients.

At 05:03–05:06 UTC I wrote `squares-normalized-affine.tex`. Two independent real norms in different boxes give random rationals returning a given normalized label and averaging every nonzero solenoid character to zero under square dilation, subject to a spectral recurrence condition. At 05:08–05:11 UTC I obtained `squares-affine-obstruction.tex`. A description of the exceptional solenoid subgroup for equal-size norm averages gives a necessary measurable height, either Archimedean or a prime valuation, on the normalized label bundle in any affine counterexample of this class. In particular singular separate marginals of the exponents and prime phases suffice. The three files together after `squares/affine.tex` gave an 81-page temporary three-pass build without warnings. They remain research drafts requiring independent checks.


At 05:12–05:17 UTC I wrote `squares-prime-height.tex`. A family of affine suspensions at finite primes makes recurrence equivalent to simultaneous compact tests on the single rational product \(st=AB/C^2\). An explicit rational triangle of endpoints solves one sign test near the diagonal at any finite collection of places. This leaves simultaneous tests open.

At 05:20–05:30 UTC I investigated the simultaneous tests and the real height. At 05:31–05:32 UTC I wrote `squares-real-height.tex`. For a real additive homomorphism in the suspension, a refinement of the lower sieve in Proposition apbrun provides separated scales. This gives recurrence when the translations, after subtraction of a logarithmic term, are covered on each of infinitely many sparse blocks by a bounded number of unit balls whose centres can be arbitrarily large.

At 05:32–05:37 UTC I obtained a different inverse statement for arbitrary solenoid-valued measurable twisted cocycles on the real line with time shifts \(\log q\). In `squares-height-cocycle.tex` a failure of mean-square cancellation on multiplicative Følner boxes supported on primes \(1,7\bmod8\) implies a measurable coboundary on that subgroup. The proof uses conditional laws on a smaller solenoid, finite torsion removal, lifting via integer times, and a difference argument over pairs of heights. This inverse statement has no compactness hypothesis on the cocycle. In `squares-height-application.tex` I use the result to prove recurrence for measurable affine translations under an additional compactness condition on the residual primes of the lower sieve. A three-pass build after `squares/prime-height.tex` with these three sections gave 93 pages and no warnings at 05:37 UTC. The results remain research drafts pending independent checks.
