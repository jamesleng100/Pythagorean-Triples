# Short draft for arbitrary finite colours

The [standalone TeX file](finite-colours.tex) contains the complete proposed finite-colour argument and its bibliography. The [PDF](finite-colours.pdf) uses the same paper size, margins and type size as the full manuscript. This is a draft for independent mathematical review.

The TeX file can be copied by itself and run through pdfLaTeX three times. No other manuscript files or scripts are needed to typeset it. The optional `build.py` is a record of the textual assembly from the long manuscript available on 29 December 2026. Running it in this repository rebuilds the TeX file, overwriting direct edits to that file. It reads the original sections, `opening.tex`, `product.tex` and [the shorter block proof](../simpler-blocks.tex). Changes to the long draft may require updating the assembly script.

## Dependency map

Numbers in the left column refer to the short draft. The middle column gives source names from the long manuscript, omitting the `.tex` extension.

| Short section | Earlier source | What remains |
| --- | --- | --- |
| 1 | New opening and `sensors` | Claim, background and proof strategy |
| 2–3 | `mixed`, `weighted` | Scalar cancellation, concentration and the weighted law |
| 4 | `tower` | One weighted joining and independence of the first base position |
| 5 | `crossing` | Conditional operator argument |
| 6–7 | `joinings`, `components` | Sating among ergodic extensions, one component at a time, exact lines and transport of counting measure |
| 8 | `obstruction` | Only positions 2 and 3 enter the mismatch test |
| 9 | `projective` | Projective actions of the whole group of positive rationals |
| 10 | `scalar`, `derivative`, `defects`, `torsionreduction` | Fixed atoms, finite defects, moving finite sets and field equations in both characteristics |
| 11–12 | `derivative`, `levels` | Additive perturbations and the first differing coordinate |
| 13 | `sparse`, `primary` | One lifting argument for homomorphisms into principal units over either prime field |
| 14 | `defects`, `deflift`, `torsionreduction` | Principal units with finite defects and a joint localization proof |
| 15 | `relative`, `compact`, `transport`, `torsionreduction` | One transport and conditioning argument for both characteristics |
| 16 | `blocks`, `torsionreduction` | A shorter block proof and exclusion of prime-order matches |
| 17–18 | `sensors`, `slopes` | Positive characteristic scalar argument, the ordinary triangular lower bound and passage to integers |

## Omitted branches

- The detailed literature and introductory surveys give way to a short background paragraph.
- The two perfect-correlation arguments and the dedicated three-colour proof are omitted. This removes `exact`, `box`, `three`, `closed`, `cosets` and `proof`.
- The separate structured-system results are omitted. This removes `square`, `field`, `connected`, `torsion`, `global`, `affine`, `unit` and `inverse`. The positive-characteristic field argument uses the valuation extension theorem directly.
- The weakly mixing and fixed-group special cases from `relative` and `compact` are omitted. Their short definitions reappear in Section 15. The separate estimate `escape` is omitted.
- The alternative inverse results and recurrence route given by `intrinsic`, `splitting`, `signed` and `convergence` are omitted.


## Where the proofs change

1. Section 6 sates a single weighted system among ergodic extensions. The inner square uses one typical ergodic component. The product law of the two incident parameters follows by integrating a measurable property of the pair over component laws. This avoids measurability questions for the separate outer ultralimits.
2. Section 8 replaces the positive kernel on the torus with a product of conditional probabilities. Under avoidance the product vanishes. The truncated product integrates to the real inner product of two vectors whose restrictions to any list containing the constant index have a common positive lower norm bound. Closeness on one positive-measure set gives the contradiction.
3. In Section 10 the argument for a real coordinate on the second ratio fixes the small-prime cutoff. Gaussian testing first makes every real-frequency twist pretentious with trivial Dirichlet part. At that fixed cutoff the weighted scalar estimate already applies. A discrepancy at any larger prime kills almost every frequency by summing its exponent. This removes the need to prove a separate ordinary Euler-product distribution theorem.
4. Section 11 allows a fixed additive map of finite defect and a varying genuine homomorphism in one argument. Only the genuine homomorphism is allowed to change with the scale. Three differences on each of seven directions suffice because the weight in the other variable has degree two and the total order 21 exceeds four.
5. Section 12 tests cosets with one slot determined by the others. Haar measure on the annihilator projects onto the full character group of that slot. This handles the last jump in Section 13 without extending families of characters measurably.
6. Section 13 retains the general finite-subgroup concentration bound. In characteristic zero each orbit group of principal units is torsion-free. The finite lifting subgroup and local unit maps therefore vanish there, so only the valuation argument remains. In characteristic ℓ the determinant argument needs only modules killed by ℓ.
7. Section 14 uses one localization argument in both characteristics, including the case where the first vector reduces to zero. Section 15 removes the primary part of the central kernel by a longest surviving product of augmentation operators before applying the projective argument. This is used only to contradict a nonzero tuple in positive characteristic. In characteristic zero the original tuple is retained throughout.
8. Section 16 uses a σ-compact group of actual transports. In the kernel over the rotation, displacement of a block point within its orbit has a positive lower bound whenever it moves. Thus fixing one point fixes every point reachable by a chain of sufficiently short steps. On two such components the commutators of small elements act trivially. The resulting discrete abelian quotient and compact-range section suffice for the prescribed pair of families.

## Verification status

The standalone source compiled with three pdfLaTeX passes. The final log had no unresolved references, missing citations, multiply defined labels, or overfull or underfull boxes. These checks concern the manuscript and its internal references. The mathematical argument remains provisional, especially the use of the algebraic group configuration theorem and the finite-defect module and transport reductions.


## Optional quantitative extension

[direct-bound.tex](direct-bound.tex) gives a separate direct bound depending only on the number of colours. It combines the product argument of Section 8 with random colour codes on a finite collection of normalized labels. It avoids the affine realization, though the bound is much smaller than the Ramsey bound from that route. The optional section was checked by inserting it immediately before the bibliography. It is excluded from the 72-page core paper.
