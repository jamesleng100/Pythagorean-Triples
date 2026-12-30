# Scalar descent for the full stationary tower

Verification, 2026-12-30 05:57 UTC. Prior dependencies in the same series are notes 58, 59, 61, 63 and 64.

## The successor step

The stationary construction is monotone, and $\mathcal H$ already lies in $\mathsf C(X\mid\mathbf0)$. Hence starting from $\mathcal H$ gives the same terminal factor. In an ergodic system the mixed theorem starts the induction. At a failing successor step one may subtract the $V$-projection in the chosen position, since the other two tests are centered over $\mathcal H$ and the induction hypothesis applies to every bounded $V$ test. Compressing the pretentious projection fields by the equivariant centering projection and using their spectral cutoffs therefore gives a bounded projection-range test of finite rank, still centered over $V$, with nonzero contribution after approximation. The bounded frame statement of note 63 justifies the finite sums and the selection.

In the conditional data $p$ the indicated slot has its original law given $v_i$ by disintegration of the single-state law. The opposite pair has the specified product law by the induction hypothesis. Thus the conditional expectation field $W_p$ is a contraction on the exact Hilbert spaces in the text, equivariant under the common time action. For a rank-at-most-$m$ projection $E$, compression $W_pEW_p^*$ is positive of trace at most $m$, and partial trace and positive averaging preserve this bound. Equivariance means that replacing $E$ by its translate produces exactly the translate of $Q_j$ after conditioning back onto $u_j$. For two rank-at-most-$m$ projection fields $E,E'$,
\[
 \|\operatorname{Tr}_{k}W_p(E-E')W_p^*\|_{\rm HS}
    \le \|W_p(E-E')W_p^*\|_1
    \le\sqrt{2m}\|E-E'\|_{\rm HS}.
\]
Here the first norm on the right is trace norm, using duality with bounded operators for contraction by partial trace. Conditional Jensen and the unchanged marginal at $v_i$ give exactly the asserted integrated estimate. Hence the output $Q_j$ is pretentious by the same-cell criterion, without any claim that $E$ is invariant.

The conjugation at the tested opposite slot is appropriate. For an orthonormal frame $e_l$ of $E$ and test $g$ there, the quadratic form on $\bar g$ equals the integrated sum over $l$ of the squared $L^2$ norms in $x_k$ of
\[
        \int (W_p e_l)(x_j,x_k) g(x_j)\,d\mu_{u_j}(x_j).
\]
Thus if $g$ is orthogonal to the conjugated range, the original contribution vanishes for every bounded partner in the remaining slot. This also justifies working directly with the bounded conditional projection to $S(X\mid A)$, since its complement is orthogonal to that range. Repeating for the other slot uses the same original $E$. The next round starts from a new opposite test, compressing by the equivariant projection off $\mathcal H$. All three tests can consequently lie in the indicated $\mathcal W_0$.

Projection to $\mathcal N_X^\perp$ is equivariant and $A$-linear. Left composition with this operator preserves pretentious kernels, and their ranges lie in $S(X\mid A)$ by cutoff. The projection preserves orthogonality to $\mathcal H$ since $\mathcal N_X$ contains $\mathcal H\ominus A$ and is orthogonal to $A$. The removed term has zero limit by the defining test of $\mathcal N_X$. A possibly unbounded projected test is replaced first by a bounded finite-block approximation while the other two are still bounded. Subsequent approximations can then also use fixed bounded partners. Restricting to bounded block sizes before using the frame estimates is legitimate by density in the countable orthogonal sum.

## The labelled joining

All three label bundles are available before selecting the reference in the common drift argument. Each has pretentious spectrum by the block decomposition. With the joining $(w,y)$ thus chosen, the three counting coordinates can be lifted independently over $w,w,y$. For any valid fixed slope, the separate shifts at the legs carry the individual label sets bijectively to those over the actual points. Since each moved label uses only its own previous label and original base point, the product of these maps counts every triple of actual blocks, regardless of dependence of the slope on the shifts. Hence the scalar functional on the blocks is nonzero on a set of positive measure for the product of the slope law with this counting extension.

The block tensor is equivariant by uniqueness of the conditional laws. It is measurable from countable frames, also when the block sizes have no global bound. On each ergodic component each unshifted size is constant since the action carries whole blocks by unitary maps. A positive set of components has nonzero tensor on a set of positive joint measure. The countable-parameter disintegration and componentwise coset theorem of note 64 exclude every pretentious coset for the first leg on almost every component, since the unshifted block is contained in $\mathcal W_X$ over $w$. The finite-dimensional decomposition into irreducibles and selection of a fixed triple of summands can now be made within one component. The invariant norm of a nonzero projection is a positive constant almost everywhere for the selected slopes, including on infinite components. The localized graph theorem in note 64 then contradicts the first-leg exclusion.

The choice of the first leg is independent of which position triggered the original failure. First descent has supplied all three slots in $S(X\mid A)$, so the special null module is needed only at this one leg.

## General systems

For the passage to components start at $\mathcal H$, so the base contains the whole invariant factor at every step. Its restrictions are contained in the component $\mathcal H$ spaces, by a countable dense family of functions with countable coset support and disintegration of their fixed Borel spectral projections. The restriction of $A$ equals the component pretentious factor by the ordinary spectral calculus. If $V$ is an intermediate base, then the relative square $X\times_V X$ disintegrates over the invariant factor of $X$ into the relative squares over the restricted bases, because both points have the same invariant coordinate. There is no requirement here that these latter squares themselves be ergodic.

Choose countably many pretentious finite-rank projections over $V$ with countably many sections spanning the $L^2$ space of $S(X\mid V)$ densely. Their spectral property on the relative square disintegrates over the same invariant coordinate, and the rank bounds and projection identities persist by the fibre laws. Thus the chosen sections belong to the corresponding successor over the restricted base on almost every component. If the target component base is larger, monotonicity of $S$ suffices. Passing from the countable generators to the factor on almost every component follows by choosing countably many generating indicators, approximating in global $L^2$, and taking subsequences converging on almost every component. The countable tower and increasing joins therefore give the required inclusion in the component stationary systems. Dominated convergence now passes the signed statement to the whole system.

The independent square and the individual tests use only pullback and algebra closure of the tower, both of which hold for $\mathsf C$. In particular the original spectral quotient argument on $X\times X$ then gives the mean-square statement with the original $\mathcal H(X)$. No commutation of that factor with all ergodic components is asserted.

## Two-term corollary and final verification

The drafted passage to general systems starts at $A$, which is also valid by monotonicity and $A\subset\mathsf C(X\mid\mathbf0)$. It gives the same inclusion by restriction of projection fields, with no need to restrict the original $\mathcal H$ explicitly.

After projection to $Z_{\rm ret}$, expand at $B$. One centered factor has zero conditional expectation when the other two are base functions. With two centered factors one may first divide all times by either of their times, and the remaining base multiplier is bounded. The relative pair estimate then gives vanishing in mean square. The all-base term is handled by the scalar theorem and the all-centered term is $D_B f$ in every slot. Applying the earlier centered relative estimate to the original bounded inputs before integrating gives the claimed seminorm bound without a loss from the individual centering norms.

For the last test, taking one partner constant gives the pair necessity in the designated orientation. Taking two partners centered over $B$ in $Z_{\rm ret}$ kills both their $\mathcal H$ projections and leaves them unchanged under $D_B$, so the two-term formula gives the second necessity. The pair test passes to the $B$-projection by projecting the partner. The scalar theorem on $B$ and the assumed second test then give sufficiency. The claim deliberately leaves possible cancellation in the centered quadratic term.

**Conclusion.** I find no failing implication in the completed scalar-tower chapter on the stated dependencies.


## Source at 06:00 UTC

```text
852e43a30f0afd734485ee10713465c0117fe31247f5ddedc9f8653ebc20ceb8  exploration/lead-dec30/scalar-tower.tex
```
