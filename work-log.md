# Work log

All times are UTC. Entries summarize work as it became available. The [research timeline](research-record/timeline.md) and [dated files](research-record/README.md) give the earlier history, exact save times and individual reports. The [review index](research-record/reviews.md) tracks the mathematical checks and corrections.

## Status

* The [finite-colour manuscript](finite-colours.pdf) proposes a proof of partition regularity for Pythagorean triples. Its [three-colour counterpart](three-colours.pdf) uses the equality case of the pair estimates. Both await independent mathematical review.
* For the ordinary Pythagorean correlation, the [full manuscript](pythagorean-triples.pdf) gives conditional inverse statements. A concrete description over every moving base is still under investigation.
* The [three-squares paper](squares.pdf) has partial results. The question for arbitrary positive multiplicative density and **distinct** $x,y,z$ with $x^2+y^2=2z^2$ is open here.

## 30 December 2026

| Time | Work and outcome |
| --- | --- |
| 02:17–02:26 | **Verification** read §§1–18 of the standalone finite-colour draft. The [five reports](research-record/2026-12-30/verification) examine the main implications and the two later arithmetic inputs to §2. The first pass found no fatal gap. |
| 02:18–02:28 | **Lead** collected the shareable drafts, review notes and programs, checked the hashes and reconstructed the timeline. The [first archive commit](https://github.com/jamesleng100/Pythagorean-Triples/commit/e189b7fb1bcd6a04f6a014f0220c8353ea2495fa) includes 372 dated files, the original user prompt and a mathematical guide. |
| 02:21–02:34 | **Simplification** supplied a [shorter moving-difference proof](research-record/2026-12-30/simplification/moving-difference.tex) and a [new alignment test](research-record/2026-12-30/simplification/unit-alignment.tex) using bounds for unit equations. The latter concerns normalized transports that permute coordinates with restricted coefficients. Verification is checking the assumptions. |
| 02:29–02:35 | **Lead and verification** clarified field independence, the tolerance in the finite-list assertion, and the ambient group for rational squares. Both affected PDFs rebuilt cleanly. The [second pass](research-record/2026-12-30/verification/06-scope-clarifications.md) and [review index](research-record/reviews.md) distinguish manuscript versions. |
| 02:32–02:35 | **Lead** tested a necessary condition for two-colour avoidance of three squares. Under an invariant measure, a triple and its reciprocal have equal monochromatic probability by the sign identity. The [search](research-record/2026-12-30/lead/both_directions.py) uses both orientations. At rational height 50,000 the subgraph remaining after pruning vertices of degree below four was satisfiable. Larger time-limited runs were inconclusive. This experiment does not settle the two-colour question. |
| 02:35 | **In progress.** The lead is studying three-square recurrence and finite configurations. Verification is checking the ordinary inverse theorems, including the stronger norm statements. Simplification is studying which cocycles force alignment over arbitrary bases. |
| 02:35–02:40 | **Verification** checked [descent](research-record/2026-12-30/verification/07-ordinary-descent.md), [the moving difference](research-record/2026-12-30/verification/08-moving-difference.md), [moving targets](research-record/2026-12-30/verification/09-moving-targets.md) and [norm convergence](research-record/2026-12-30/verification/10-ordinary-norm.md). These checks retain the original mixing or base hypotheses. |
| 02:38–02:44 | **Lead** found a finite spectral argument for two-colourings invariant under multiplication by fourth powers, then a version for cubes. See the [experiment summary](research-record/2026-12-30/lead/finite-orders.md). Exact lower bounds and an independent checker are in preparation. |
| 02:41–02:47 | **Simplification** proposed a [criterion for compact leg averages](research-record/2026-12-30/simplification/compact-pair.tex) and [a finite-dimensional matrix extension](research-record/2026-12-30/simplification/matrix-cocycle.tex). The latter would allow arbitrary measurable matrix cocycles under the stated compactness and dispersion hypotheses. **Verification** is checking the extension. The [first criteria report](research-record/2026-12-30/verification/11-cocycle-criteria.md) treats the earlier variants. |
| 02:48 | The lead is testing bounds for single sets and checking the finite-order computations. The first sixth-root searches produced assignments below the required threshold on small lists. A larger search timed out. |

## 29 December 2026

The [role-by-role record](research-record/timeline.md) and [26 commits](research-record/2026-12-29/commits.md) cover the three-colour proof, the proposed extension to arbitrary colours, the distinction between weighted and ordinary correlations and the three-squares density bounds. The [file index](research-record/2026-12-29/index.md) links all 364 archived work products for this day.
