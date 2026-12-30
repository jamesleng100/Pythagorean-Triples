# Route from the shorter draft to the scalar formula

Insert `scalar-distilled.tex` after the proof of the positive-characteristic scalar theorem. This uses the structural and arithmetic results of `finite-colours.tex` alone. The extra text gives the Haar formula and both minimal signed factors in about five pages. The argument is independent of the obstruction theorem, the recurrence theorem with torsion-free transport and the second assertion of the matching proposition about several simultaneous frames. Those can be removed if the finite-colour corollary is derived from the Haar formula via the random edge colouring.

The construction works simultaneously for every weighted limit. It uses relative square kernels, averages finite sets in each row class, and invokes Poincaré recurrence to split a translation on an independent pair. This last step also works directly in the long draft as a replacement proof of the untwisting lemma.

Additional files can be included after that section.

* `scalar-series.tex` gives a formula on the original system indexed by ergodic finite sets and an explicit inverse bound for a single event.
* `scalar-conditional.tex` recovers the conditional mean-square result.
* `scalar-meansquare.tex` shortens the proof of affine untwisting in the unconditional mean square by two direct applications of recurrence.

I compiled all four insertions in a temporary copy of `finite-colours.tex` with two passes of pdfLaTeX. The last log has no warnings.
