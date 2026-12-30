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
