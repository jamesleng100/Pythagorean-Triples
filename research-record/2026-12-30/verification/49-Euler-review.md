# Second check of the Euler and marking arguments

Verification, 2026-12-30 05:12 UTC. This supplements [42-euler-marks-review.md](42-euler-marks-review.md), with emphasis on the analytic prerequisites and points where absolute continuity is needed. I found no additional gap under the stated spectral assumptions.

## Local laws and three convolutions

For odd $p$, a uniform projective direction has four disjoint simple zero or pole residue classes for the leg map. Each direction occurs with probability $1/(p+1)$. On each such ball the map or its reciprocal furnishes a measure preserving coordinate. Thus the valuation mass at each $j\ne0$ is
\[
 \frac{2(p-1)}{p+1}p^{-|j|}.
\]
In particular the odd-prime variables are centred, have variance $O(p^{-1})$, and their conditional unit law at a nonzero valuation is Haar. Concentration of any finite set of small primes on exceptional valuation subsets is harmless since the law of a signed sum of at least three copies has full support at each prime. This follows already from the two tails of the single law. Those finite unit laws are absolutely continuous by the local inverse theorem off a finite critical set.

The sixth moment is sufficient even at higher conductors. At conductor $p^a$ with $a\ge2$, linearization on balls modulo $p^{\lceil a/2\rceil}$ and primitivity force $1+x_0^2$ to vanish modulo $p^{\lfloor a/2\rfloor}$ for a contributing ball. The proportion is $O(p^{-\lfloor a/2\rfloor})$ with absolute constant by simplicity of the possible roots. Hence the sixth-power sum over these conductors is bounded by a constant times $\sum_{a\ge2}p^{a-6\lfloor a/2\rfloor}=O(p^{-3})$. At conductor $p$ the character bound costs $O(p^{-2})$ in sixth moments after summing over characters. Conditional on all valuations being zero the convolution thus has squared density norm $1+O(p^{-2})$. For the other tuples it is Haar. Jensen's inequality gives the same bound after conditioning only on the sum of valuations. This summable defect justifies the infinite product via an $L^2$-bounded density martingale.

## Eigenfunctions and uniformity

The exponent series for each pretentious character converges by summability of the independent centred variances, apart from finitely many harmless terms. Fubini against a maximal spectral type works for any finite tuple whose individual laws are absolutely continuous with respect to a reference law of convergence. All multiplication and inversion identities on such tuples follow from the scalar partial products. No independence is required at this last step. The spectral approximation gives joint strong laws on finite lists, also for adjoints. Positivity and indicator preservation pass by closedness, producing the measure-algebra maps. On infinite measure the limits of indicators of finite-measure sets suffice by exhaustion.

In the converse, after a unit Fourier coefficient is taken the remaining twist is $\lambda$. If there is no matching archimedean phase, the increasing continuous sums $A_Z$ tend to infinity uniformly on compact sets. The diameter of each sublevel set is at most $O_{T,Y}(e^{4R}/\log Z)$ by the weighted Euclidean triangle inequality and the elementary upper estimate on $\zeta(1+1/\log Z+it)$. Even a very small value of this zeta function strengthens the needed lower bound. The characteristic-function estimate gives $|\widehat K_Z|^2\le e^{-12A_Z}$, so the level decomposition yields $o(1/\log Z)$ for its integral on compact sets. For Schwartz tests of compact frequency, Cauchy–Schwarz on an interval of length $O(\log Z)$ controls the central $L^1$ norm. The bound $\mathbb E|S|=O(\log Z)$ and Schwartz decay handle the tails. This rules out the bounded eigenfunction by cylinder tests. When $\lambda=1$, the level estimate gives $O(1/\log Z)$ on the whole frequency interval and the little-oh bound away from zero. Vanishing of the test transform at zero therefore suffices. Taking translation differences makes the function independent of the real coordinate. The valuation tail law gives constancy after the unit Fourier uniqueness step.

For a family of equivariant unitaries, direct integral and Fubini reduce any putative vector outside the pretentious space to the forbidden scalar eigenfunction. On a partial domain only nonsingularity and countability are needed to extend to its saturation. The support is conull by ergodicity. Uniform approximation in the scalar variable persists on each translate by the fixed-in-parameter unitaries, so finite covers up to small measure suffice for the tightness assertion.

## Passage to the actual leg ratio

The successive successful marked steps admit threefold composition because the restricted target marginal at each step is dominated by the original measure. Conditioning on the sum and saturating by the actual shifts yields the marks on the reference law. The maximal marked identity support and the code of its conditional sections are essential. On each fibre almost all nonempty sections of the support are positive-measure classes. Comparing two marked maps by composition through the maximal identity coupling forces a common induced action on this countable code extension. The unitary criterion then puts the code inside the pretentious factor itself. This makes the maximal support conull, permitting replacement of the marked identity pair law by the conditional product while retaining its conditional marks.

The Leg bridge uses only separately dominated endpoint marginals. With the initial and final points tied by the actual leg time, draw the interior points independently above the successive base coordinates. Each edge separately then has the required conditional product, permitting the composition of ten marks. For tightness one can enlarge counting from the preceding truncated labels to all labels at the input of the current edge because the preceding maps are bijections pointwise. Therefore each fixed finite truncation costs only the corresponding tail of the single-edge reference law. This proves the required conclusion even with dependent edges.

## Source digests at review

```text
39ef408f74b27b19133575b97b2cbc6826d4e9674173c44780985f6830f2ba06  sections/quasi-pair.tex
3d5bd1158af4feb7c8d93d986e96f1c280fb3d909580ab2e2764dd4474caf00d  sections/spectral-uniform.tex
2529b1ef6e37aa400a9e8fcd0f341d9e6c1f94558562c008f7d7ea43efe872c4  sections/euler-lifts.tex
ce5179ba6bc950642e0f966a94d919953117d023e15bacdb6134bced2a270bee  sections/uniform-lifts.tex
c239922512e7779ff085ab5c7b67dc12cef814bce1e3fb18f2400348cbd4730d  sections/euler-marks.tex
78d108413ccf294cafc48a55905f54524f148cbfeca44cf84f4c23b87c666a75  sections/leg-bridge.tex
0aa1bdfb207b4717501a242f6cb352936f8add799522511db5d17aeab06d8328  sections/leg-marks.tex
```
