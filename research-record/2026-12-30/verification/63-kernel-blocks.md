# Finite pieces of the first moving module

Verification, 2026-12-30 05:54 UTC. This reviews scalar-kernels.tex. Here $A=\mathcal P(X)$ and $A\subset V$.

## Pretentious Hilbert–Schmidt fields

The same-cell criterion used in the text is valid for any unitary representation. If the vector has pretentious spectrum, its cell-conditional mean-square variance tends to zero by spectral integration of the scalar cell estimate. Conversely the average of a vector with spectrum off $\mathscr P$ tends to zero on each fixed cell by scalar cancellation. On that orthogonal subspace the limiting conditional variance therefore equals the squared norm for every fixed finite partition in the sequence. The independent same-cell difference is twice this variance. This proves the criterion.

On fields with bounded fibre Hilbert–Schmidt norm, composition is Lipschitz on bounded balls and the adjoint is isometric, so both preserve the criterion. The fibre norm is itself a Lipschitz function of the field, equivariant under time, and therefore belongs to $L^2(A)$. This supplies admissible truncation on base sets. Multiplication by a fixed equivariant essentially bounded operator field is an intertwining linear operator on Hilbert–Schmidt sections, hence preserves spectral support. The positive spectral cutoffs used in item 1 have rank bounded by $\|K_v\|_{\rm HS}^2/\delta$. Approximating a continuous cutoff vanishing near zero by $t p(t)$ controls the Hilbert–Schmidt error by the uniform approximation error for the quotient times $\|KK^*\|_{\rm HS}$. Approximants of the indicator of $(\delta,\infty)$ can vanish below $\delta/2$ and at $\delta$ for the eventual pointwise limit, so dominated convergence is also available in the presence of an atom at $\delta$.

For item 2 a bounded pretentious kernel maps bounded sections into $S(X\mid V)$ by the kernel approximation in the stationarity lemma. A general projection kernel can first be truncated in value inside the pretentious factor of the relative square. For a bounded section the error is at most its bound times the kernel $L^2$ error. Approximate an arbitrary section in the range by applying the projection to bounded approximants of that section.

Conversely any vector orthogonal to all such ranges may be truncated on $V$ to have bounded conditional norm, since the ranges are $V$-modules. At a fixed truncated pretentious kernel $K$, its pointwise range lies in the closed span of the ranges of the spectral projections for $KK^*$ at positive rational cutoffs. Orthogonality against all sections of those projection fields is pointwise orthogonality, so the vector $f$ gives
\[
    \langle f\otimes_V\bar f,K\rangle=0 .
\]
The bounded conditional norm ensures $f\otimes_V\bar f\in L^2$. Exhausting the truncation proves orthogonality to every pretentious kernel. The mean leg translate of this tensor tends to zero in norm. Pairing with $F_N\otimes_V\bar F_N$ gives the vanishing averaged squared conditional inner product of $T_r f$ with every uniformly bounded moving test $F_N$. This is precisely enough for the bounded finite sums with coefficients in $V$ in the definition of $S$. Taking their approximation error to zero and removing the initial truncation proves the converse.

The diagonal assertion does require bounded finite rank. For a rank-$m$ field, a measurable singular vector expansion defines its fibre diagonal in $L^1$. Integration against a bounded function gives the trace after left multiplication, so it is independent of the frame and equivariant. The difference of two rank-at-most-$m$ fields has rank at most $2m$, yielding
\[
   \|\operatorname{diag}K-\operatorname{diag}L\|_1
    \le\sqrt{2m}\,\|K-L\|_2.
\]
For any bounded Lipschitz truncation, the squared $L^2$ difference is bounded by a constant times this $L^1$ difference. The same-cell criterion then puts the truncated diagonal in $A$, hence the whole diagonal is $A$-measurable. For a projection the conditional mean of the diagonal over $V$ equals the rank, and since $A\subset V$ the diagonal already equals that mean. This bounds every normalized frame member by $\sqrt m$.

## The countable label construction

Now $V=A$. Compression by a closed invariant $A$-submodule projection is fibrewise and preserves pretentiousness by intertwining. The compressed positive fields $PKP$ for projection kernels $K$ have spectral cutoffs as above. A vector in the submodule orthogonal to every cutoff is killed by all such compressions and hence by every $K$, so their ranges are total. Closure under bounded base multipliers identifies the pretentious fields with all square-integrable sections of their closed fibre span. In particular any measurable selection in the fibre algebras with bounded Hilbert–Schmidt norm belongs to the same spectral class. Countable dense bounded sections suffice for the algebra properties by continuity of products and adjoints.

The splitting of a finite-rank projection into minimal projections uses only finite-dimensional self-adjoint spectral calculus. For the successive orthogonalization take an already retained orthogonal sum $P$ and a new minimal $E$. In the nonzero case $E(1-P)E=cE$ with $c>0$. Thus $c^{-1/2}(1-P)E$ is a partial isometry in the algebra, even if the identity is outside it, since $(1-P)E=E-PE$. Its range projection is minimal. The new family preserves the span of the ranges processed so far. Minimal corners between two retained projections are zero or one-dimensional by taking both squared operators and comparing to a fixed nonzero partial isometry. Composing isometries proves the equivalence relation. The canonical groups of equivalent projections do not depend on the enumeration, since any other minimal projection has a nonzero corner with some retained member, and no nonzero corner can link two distinct classes.

On a class of equal rank $m$, use coherent frames transported from one reference projection. Each corner matrix unit is a measurable selection after restriction to a fixed rank and indices. Its Hilbert–Schmidt norm is $\sqrt m$, so its diagonal is base-measurable by the preceding argument. The diagonal is therefore its fibre mean, giving the identities
\[
  \sum_{j=1}^m f_{ij}(x)\overline{f_{kj}(x)}
                =m\,\mathbf1_{i=k}.
\]
Countability makes these simultaneous almost everywhere. The row vectors in $\mathbb C^m$ are nonzero and mutually orthogonal, so there are at most $m$ of them. This proves the dimension bound $m^2$ on the whole block. The sum of the finitely many orthogonal projections for the block belongs to its fibre algebra. Normalization by the square root of the rank gives a measurable orthonormal family in Hilbert–Schmidt norm. The induced map of the counting-bundle space into the pretentious fields is isometric and equivariant by intrinsicness of the block partition.

**Conclusion.** The section establishes the claimed first-stage decomposition. The rank bound depends on the minimal rank of each block separately, as required. It does not bound the total number of blocks, and the use of a counting measure in the next section is essential.


## Source at 05:55 UTC

```text
00d2acef353963ae895866f0969cafb8442c7b87c7e77b076a0422642f89a5a2  exploration/lead-dec30/scalar-kernels.tex
```
