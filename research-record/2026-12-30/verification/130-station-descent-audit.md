# A check of the four-point descent lemma

Verification worker, 30 December 2026, 08:57 UTC.

Source reviewed in exploration/lead-dec30/station-descent.tex. I find the descent valid under its stated homogeneous kernel assumption. The assertion is conditional on that assumption, which the subsequent stationary tower argument is designed to supply.

* The measurable centres of the affine kernels have a triple defect D with a homogeneous, singular law after adding Haar on the sum of the three error groups. The centres themselves need not belong to the sparse adelic subgroup. Only D needs lifting. The sign check is
  \[
   (A_{12}+A_{23}-A_{13})-(A_{12}+A_{24}-A_{14})
    =(A_{23}+A_{34}-A_{24})-(A_{13}+A_{34}-A_{14}).
  \]
  Injectivity on the sparse subgroup transfers the identity to the lifts.
* Conditional law of an invariant countable sequence given a single vertex in the relative triple is constant. This follows separately on the cylinder generators by ergodicity of the vertex system. The quantile chosen from that law is admissible, since it works at almost every base point and each of the two prime tail conditions passes to fixed lower quantiles. At fixed vertices 1,2, the lifts at triples 134 and 234 are both in the chosen lattice except with probability at most twice the tolerance. This is the bound which implies a strict majority for 123 modulo the lattice. Using a separate auxiliary point for each prime is legitimate. The representatives still have both tail conditions by intersecting their majority events with the conditional lower quantile events at the given pair. For the translated majority, jointly enforce only the upper and lower majorities and the two other edge estimates. Conditioning those latter estimates on vertex 1 or 2 alone suffices.
* For the real coordinate the absolute median of the nonzero part produces a genuine positive homogeneous function of the base when needed. Subtracting the three pair medians leaves a bounded closed error. Integration over a fourth draw is then legitimate without an integrability assumption on the original centres.
* In the case of an almost sure stabilizer t distinct from 1, comparing translation at qt and tq gives the stated quotient coboundary after division by the nonzero rational 1−t². In the free case [Gao and Jackson, Corollary 8.2](https://sites.math.unt.edu/~sgao/pub/paper30.pdf#page=62) applies to countable abelian groups acting on a standard Borel space. The old transports preserved under every finite amalgamation give one Borel transport on the union. Freeness ensures the multiplier on the lifted affine transport is precisely the required rational square.

The homogeneous hypothesis alone must not be inferred from the existence of a coset factor. For example, let the system be Haar on the solenoid L with rational time q acting by multiplication by q². Every nonconstant Fourier orbit realizes the regular representation, whose Haar spectral type gives zero measure to the pretentious subgroup and its translates. The coset factor is therefore trivial. On the third relative power over that factor the point mass at the first coordinate is a homogeneous kernel, almost surely outside the sparse group. This system is excluded by the stationary tower hypothesis in station-hom.tex.

For transferring nonvanishing under the descent identity, one may convolve the corrected phase with the sum of **all three** lattices, including the stationary coordinate. The third is needed for the transformed affine rule on the limiting joining. With this choice the corrected law passes exactly to the lower cocycle, and the product-test formula just restricts each side to the annihilator of the corresponding lattice.


## Source at 08:57 UTC

```text
286e98da158337a8e8498a0c8374b6161b8e9b5c8fd700f880cc6b7245c2caee  exploration/lead-dec30/station-descent.tex
```
