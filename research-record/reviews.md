# Reviews of the proposed partition regularity proofs

**Status on 30 December 2026.** Several internal reviews by AI agents examined the mathematical arguments. They identified corrections and exposition issues. They did not find a fatal error in the main deduction. These reviews share a project context and may share blind spots. There is no independent human referee report or full formal proof in this record. In particular, “independent” in some file titles refers to a separate pass within this project.

The [comparison with Hexagon v2](hexagon-v2.md) locates the two clarifications in the posted 57-page version and maps its sections to those of the standalone draft.

## Simplified manuscripts

* **Arbitrary finite colours.** [Report 363](2026-12-30/verification/363-partition-simplifications.md) reviews the two prime blocks and shortened arithmetic. [Report 364](2026-12-30/verification/364-final-integration.md) checks their integration in the [48-page source](editions/partition-simple.tex). In the [formatted paper](../partition-simple.pdf), Theorem 6.1 and Proposition 6.2 give the characteristic factor and the deduction for colourings.
* **Three colours.** [Report 365](2026-12-30/verification/365-three-simple.md) checks the integration of the simplified argument with the separated pairs, the equality case, and the finite and infinite group alternatives in the [24-page paper](../three-simple.pdf). It is an integration check. The earlier [circle argument](2026-12-29/exploration/review-three.md) is relevant to §11. Two notation clarifications were applied after the check.
* **Density regularity.** The [scope of the final pass](2026-12-30/verification/364-final-integration.md#square-density-manuscript) matters. The second reading of the assembly stopped at the local functional equation. The later steps were reviewed separately while in draft. The [table below](#the-density-argument-for-square-coefficients) identifies these reports.

The [edition guide](editions/README.md) gives the copies used during review and a table of the new numbers.

## Earlier partition regularity manuscripts

The [66-page manuscript](../finite-colours.pdf) uses the numbering of the reviews below. The [57-page revision of Hexagon v2](../Pythagorean.pdf) has an extra section on provenance, so the numbers shift by one from §3 onwards. The [three-colour paper](../three-colours.pdf) has a separate ending. The [full manuscript](../pythagorean-triples.pdf) includes many further claims. Checking the standalone proof does not check all those applications.

| Scope | Internal reports | Main issue to check |
| --- | --- | --- |
| Three colours | [First review](2026-12-29/exploration/review-three.md) | The step from equality in the pair estimate to a common compact group, and the finite and infinite alternatives |
| Earlier arbitrary-colour drafts | [72-page version](2026-12-29/exploration/review-short.md), [ergodic theory](2026-12-29/exploration/review-ergodic.md), [arithmetic](2026-12-29/exploration/review-arithmetic.md), [citations](2026-12-29/exploration/review-citations.md) | Which statements and dependencies changed during shortening |
| 66-page version | [29 December review](2026-12-29/exploration/review-fresh-66.md) and the five reports below from 30 December | The entire implication, including forward references |
| §§1–5 | [Dynamical inputs](2026-12-30/verification/01-dynamical-inputs.md) | Common weighting, the relative mixing factor, and the two operator identities at a crossing |
| §§6–9 | [Conditional lines](2026-12-30/verification/02-conditional-lines.md) | Admissibility of the extensions and the passage to common lines on each component, then the finite obstruction and projective rank estimate |
| §§10–14 | [Arithmetic and lifting](2026-12-30/verification/03-arithmetic-and-lifting.md) | Uniformity when finite lists vary with scale, principal units and localization |
| §§15–16 | [Transport and geometry](2026-12-30/verification/04-transport-and-geometry.md) | Compact ambiguity in the label action, the finite change of frame and exclusion of off-diagonal matches |
| §§17–18 | [Positive characteristic](2026-12-30/verification/05-positive-characteristic.md) | Minimal faces, uniform field-degree bounds, and the passage from weighted to ordinary recurrence |
| Quantifiers | [Second pass](2026-12-30/verification/06-scope-clarifications.md) | Finite rank, the choice of the finite set and the order of grid and averaging limits |

## What changed

* In the parameter-box discussion, the additive map is $a/s\mapsto as[1/s]b$. Omitting the factor $s$ can already give inconsistent values for $1/1$ and $2/2$. The corrected formula appears in [the box section](../sections/box.tex). The three-colour deduction does not use this variant.
* In Section 17 of the standalone proof, using cardinal addition for infinite ranks would give a false criterion for field independence. The [correction](2026-12-30/lead/definitions.md) tests finite tuples. The fields used in the degree argument have finite relative rank.
* Section 10 now says explicitly that the finite list for the values of a homomorphism can depend on the allowed exceptional probability. For instance the valuation at 2 has unbounded support on the first leg even though the prime exceptional set is finite.

The fresh checks used [this source](https://github.com/jamesleng100/Pythagorean-Triples/blob/e189b7fb1bcd6a04f6a014f0220c8353ea2495fa/finite-colours.tex) with SHA-256 beginning `66778d03`. The text after the two clarifications in §§10 and 17 has digest `0aa84e6ee77197d05e7daf7e77a744f31508987812b3a9119ed3d03c09fb6747`.

For an external review, the points with the most interdependent hypotheses are the two conditional laws at the crossing in §6, the passage from labels to actual equations in §15, and the independence and uniform field-degree comparisons in §17. The computational checks in the [repository](../checks) address only specific finite assertions.

## Follow-up checks on 30 December

The [second arithmetic audit](2026-12-30/verification/55-finite-colours-stress.md) rechecks the main arithmetic steps of the 66-page proof, including the final field-degree comparison, the lifting argument and the uses of uniform estimates. The manuscript under review has the second digest above.

The ordinary inverse theorems are separate results, with their own internal reports.

| Scope | Internal reports |
| --- | --- |
| The last reduction to normalized quadratic phases | [Alignment](2026-12-30/verification/46-alignment-audit.md), [moving targets](2026-12-30/verification/47-moving-review.md), [general labels](2026-12-30/verification/48-all-labels.md) |
| The test for a single function | [Relative square](2026-12-30/verification/51-ordinary-square.md), [one point](2026-12-30/verification/54-ordinary-one.md) |
| The scalar average with one distal input | [Graph, local laws and coupling](2026-12-30/verification/58-scalar-graph-audit.md), [shifts and tensors](2026-12-30/verification/59-scalar-shifts-and-tensors.md), [finite-rank descent and scalar tests](2026-12-30/verification/61-scalar-distal-audit.md) |
| Descent from the stationary tower | [Normalized orbits and relative square](2026-12-30/verification/134-station-orbits-bound-audit.md) |
| Concentration on the Pythagorean conic | [Nine-page version through §6](2026-12-30/verification/148-concentration-review.md). The subsequent [extension to the adeles](2026-12-30/verification/151-adelic-criterion.tex) was written by the reviewer and checked by the lead. |
| Signed profiles | [Review of the 21-page version](2026-12-30/verification/150-signed-review.md). The revised §5 uses the reviewer's [shorter simultaneous redraw](2026-12-30/verification/149-unit-redraw.tex). |
| Additive characters and affine pairs | [Review of the scalar arguments and conditional alignment](2026-12-30/verification/159-hyperbola-review.md). The tower in §6 is by the reviewer. |
| Algebraic relations at rational slopes | [Review of §§1–4 and the module reduction](2026-12-30/verification/164-rational-fields-review.md). Section 6 treats compact ambiguity and moving targets. |
| Rational slopes and higher relative mixing | [Review of the tower, crossings, transfer and application](2026-12-30/verification/166-rational-mixing-review.md) including the new preservation argument for products of generators. |
| Single reference, individual inputs and pairs | [Review of §§1–4 and the new §5](2026-12-30/verification/152-individual-review.md). The invariant domain of a normalized character is distinguished from the varying congruence restriction in Lemma 2.1. |

## The density argument for square coefficients

The [standalone source](../square-density.tex) and [PDF](../square-density.pdf) contain the proof. These are internal checks of individual arguments during assembly. They do not constitute independent peer review.

| Part of the argument | Checks from 30 December 2026 |
| --- | --- |
| Local slope law, the stationary projection, components and groups | [Report 353](2026-12-30/verification/353-local-slopes-audit.md) |
| Orders, homogeneous kernels and finite records | [Report 354](2026-12-30/verification/354-orders-records-energy.md) with the [stabilizer correction in 358](2026-12-30/verification/358-potential-audit.md) |
| Finite defects, commuting operators and alignment | [Report 355](2026-12-30/verification/355-local-arithmetic-audit.md) |
| Torsion estimate with polynomial coefficients | [Proof in note 356](2026-12-30/verification/356-weighted-torsion.tex) |
| Descent and local cohomology | [Report 357](2026-12-30/verification/357-local-descent-audit.md) |
| The energy increment with a fixed linear bound | [Report 358](2026-12-30/verification/358-potential-audit.md) |
| The affine inverse statement and the limiting progression | [Report 359](2026-12-30/verification/359-affine-inverse-and-density.md) |

[Report 360](2026-12-30/verification/360-square-density-front.md) covers §§1–14 of the earlier assembly, [361](2026-12-30/verification/361-square-density-coefficients.md) covers §§15–20 and [362](2026-12-30/verification/362-square-density-faces.md) covers the positive-characteristic step. [Report 364](2026-12-30/verification/364-final-integration.md) checks the two clarifications and describes the subsequent coverage. The [82-page edition](../square-density.pdf) inserts §2, which shifts later numbers by one.

The first isolated build used only the 78-page source with SHA-256 `ce7c6137cd99ba250e4e742e00fd55c2222fa269027e6153a6b407b313967ef0` and a standard TeX installation.

