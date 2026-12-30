# Arithmetic and positive characteristic simplifications

All snippets here are independent edits for the short finite-colours manuscript. The working files are separate from its canonical sources.

## A group-free last section

`sensors-frobenius.tex` is a complete replacement for the long last section on diffuse multiplicative functions. `slopes-frobenius.tex` is just its two algebraic lemmas. The version in `root-frobenius.tex` already incorporates extra field-theoretic explanations and a nice descent by expanding coefficients. I checked the changes against the original. The second vectors in the two bases need to be integral in order to make the four additions before clearing denominators. The root version currently says this twice.

The key steps are as follows.

* A bounded-degree addition correspondence may hide Frobenius roots. The minimal fields of definition of its coefficients provide a separably closed field for each lattice direction. Intersecting two ways of perturbing by a fresh direction then gives exact separable additivity. These fields differ from the starting ones by at most a fixed Frobenius depth.
* Passing to Kähler differentials of a three-direction compositum turns integer slopes into multiplication by the same integers in the prime field. Multiplication by a unit modulo ℓ preserves the corrected field. Multiplication by ℓ puts it inside its field of ℓ-th powers. Hence a high ℓ-adic valuation difference forces a large inseparable degree.
* An independent grid gives a way to move a scalar from one axis to the next in just four additions. The four auxiliary entries lie on a nonsingular bilinear incidence condition independent of the base entry. This follows by generating every flag of the rational projective plane from eight initial incidences. The lengths and polynomial degrees of the resulting determinations stay bounded uniformly in the scalar.
* Multiplicativity gives two distinct large congruent primes acting simultaneously on all axes. Move their powers to the first axis and subtract. The bounded degree contradicts the Frobenius estimate.

This removes the group configuration theorem, Weil's rational law theorem, Chevalley, and the formula for the degree on abelian varieties. The earlier `slopes-rational.tex` is a fallback via rational laws, superseded by the Frobenius proof. The reviewer recorded a positive audit in `review-frob.md`.

## Merging the middle arithmetic edits

The command below reads the long version of the arithmetic subsections and writes merged TeX on stdout. Run it against a scratch copy of the paper before editing those subsections.

```sh
python3 exploration/arithmetic-apply.py < exploration/root-finite-frobenius.tex > /tmp/groupfree/merged.tex
```

I compiled this merged source through three pdflatex passes. It gave 64 pages with no warnings. The helper needs the following four TeX files beside it.

* `arithmetic-atoms.tex` folds the finite atom estimate into the fixed atom section. Finite quotients suffice. Choose an admissible Archimedean exponent of maximal absolute value on the finite dual subgroup, then square its character. The prime sum bound forces all exponents to be negligible. For the fixed triangular ratio, applying two Gaussian rotations and the rare-label lemma gives a large atom on an ordinary interval. The references forward to the rotations and rare-label lemma are acyclic. The small real-parameter paragraph only uses bounded exponents on a positive-measure set and the continuity of translations in L¹.
* `arithmetic-escape.tex` replaces the Gaussian integral and successive reverse Fatou argument. For any finitely additive limit, if the frequencies with nonzero scalar average form a null set, an arbitrarily small frequency whose nonzero multiples avoid that set gives an exactly uniform circle coordinate. Thus the real variable escapes bounded intervals. The helper updates the two later references to this argument.
* `arithmetic-period.tex` replaces everything from ‘Concentration and logarithmic drift’ through the polynomial lemma. A single scale can be treated just modulo one, even with varying maps whose defects are uniformly bounded integers. At small scales multiply by the ceiling of the reciprocal scale, preserving the integer defect. At large scales first take the nearby homomorphism. A large progression sum for some fixed power yields a fixed further power with bounded Archimedean drift after Halász. If no such large sum exists, cancellation suffices. Near the torus limit, a finite partition and real-analytic independence directly bound the small-value event. The all-scales step uses one integer coefficient per slot and the rationality of the projection off the last slot. This removes all compactified coefficient laws, the concentration lemmas and the extra drift extraction. The reviewer checked these details in `review-period.md`.
* `arithmetic-nakayama.tex` shortens the local lifting proof. At each step record the classes of g−1 in I/mI for the ideal generated by such differences. Nakayama gives strict rational rank descent on the kernel subgroup. The helper retains the separate Noetherian local reduction in the later principal unit argument.

The helper also makes the rare-label Fourier expansion finite on each sample, and replaces the ℓ-adic compactness step by the collision probability of two independent samples. In the revised arithmetic, the compact law for the weighted ratio pair remains the underlying spectral input. The changes remove automatic continuity, compactified random coefficient laws and Gaussian testing in these sections.

## Two optional additions

* `arithmetic-torus.tex` gives a stronger general statement, independent of the main simplification. For any sequence of homomorphisms to a compact metrizable abelian group, on a subsequence their values at any finite grid of pairwise nonproportional positive linear forms are jointly asymptotically independent of the continuous location after subtracting the logarithmic drift of one continuous real flow. Orthogonality of divisibility indicators gives the one-dimensional classification directly. This snippet can follow the replacement lemma.
* `scalar-order-sharp.tex` proves sharpness of the exponent 2 in the order bound of the inverse formula. On a cyclotomic quotient of order m every nonzero homogeneous orbit has size at least m. Events of any fixed measure a in (0,1) can have deficit asymptotic to the cube of the standard normal density at its a-quantile, divided by √m. This works for both the weighted and the ordinary unweighted correlations. The reviewer checked this in `review-period.md`.

## Uniform arbitrary finite-defect maps

I also checked the reasoning in `root-defectrare.tex` and `root-defectscale.tex`. The normalized torus coordinates work for a bounded number of arbitrary real defect values as drawn there. In `arithmetic-uniform.tex` I independently used the same normalization with a shorter variant. One can take j=1 and a single fixed drift γ by retaining the finitely many Dirichlet characters involved in each Fourier mode and truncating their local valuations. The corrected joint torus variable can be the entire coefficient vector at once, since the last t coordinates are bounded and its scalar projection is Q. The assumed annulus therefore bounds the first coordinate as well. This is interchangeable with `root-defectscale.tex`. The stronger version uses `root-defectrare.tex` in place of the approximate circle estimate preceding the replacement lemma. I checked the combined /tmp/groupfree/uniform.tex through three clean pdfLaTeX passes (65 pages).

The secondary reviewer checked arithmetic-apply, the compact-group-valued drift law and the atom/escape simplifications and recorded a positive review in `review-period.md`.

The invariant mean in root-defectrare can be replaced by the telescoping formula in `arithmetic-defect-doubling.tex`, which uses the same elementary doubling idea as the floor lemma.

Pass `--uniform` to `arithmetic-apply.py` to use root-defectrare, root-defectscale and the doubling substitution together. This version reproduces /tmp/groupfree/rootmatch.tex, compiled in 65 pages without warnings.
