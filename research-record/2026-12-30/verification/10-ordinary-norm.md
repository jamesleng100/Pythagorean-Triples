# The ordinary vector averages and sampling by triples

Review on 2026-12-30 around 02:37–02:41 UTC of §61. The source is `sections/ordnorm.tex` at SHA-256 `ba3cc08f3ba351b431d767cb62b655c1bd28fdb47e11114e2d4d639381b0ef12`. This is a check of the proof against the earlier stated results in the manuscript. It does not establish those inputs independently.

## Scope

Fix one anchor $i$ and the two other positions $j,k$. Let
$$
 V(t)=T_{P_j/P_i}g\,T_{P_k/P_i}h,\qquad
 d_N(R)=\sup_{|W|\le1}\|\mathbb E_t W(t)R(t)\|_2
$$
for bounded partners and $t=(m,n)$ uniform on the ordinary triangle. In addition to $M(X\mid B)$ assume that for almost every $b$ the images of all but a summable set of primes in $D/\operatorname{Stab}(b)$ lie in a finite subgroup. The exceptional prime set and subgroup may vary with $b$. This restriction enters through coinduction and finite coset approximation.

## Trivial base

Take two independent samples $t,t'$ at the same scale. For fixed nonconstant blocks in the four-position model, let $S(t)$ be the sum of the two transported finite orbits of labels and let $S'(t')$ be minus the corresponding sum from the other pair. With $M'=\sup_{t'}|S'(t')|$,
$$
 \mathbb P\{S(t)\cap S'(t')\ne\varnothing\}
 \le M'\sup_u\mathbb P\{u\in S(t)\}.
$$
Interchanging the roles gives the bound for the other pair. A uniform lower bound on the intersection probability thus produces two moving targets of fixed positive mass. The lifts of the monomial action satisfy the hypotheses in §60, by §59 and the group construction in §53. Hence each of the four fixed blocks obeys the integer square rule on some admissible subgroup.

To pass to an actual list on $X$, the classes are distinct by orthogonality of the copies. The image of one orbit under any lift is the entire orbit of the powered classes, with no repetitions by invertibility. Conjugation and transitivity give one scalar for the whole block. For each $d\ge1$ the indicators of $(z_a/z_b)^d=1$ transform, up to permutation, to the corresponding indicators at $dq^2$. The latter dominate the former with unchanged integral of the sum, so the lifts permute the original family. A finite family permuted by these lifts and the kernel must be constant. Indeed fixed cosets capture all but arbitrarily small probability of the leg ratio. Centering over the sated base, a nonconstant member would then have positive constant variance and a conditional correlation of that size with one member of a fixed finite list on most samples. This contradicts the pair estimate. If an indicator is one, restrict away from the primes dividing $d$ and apply the same argument to the finite family of prime-to-$d$ powers of such ratios. Constancy contradicts orthogonality. Thus these four block representatives lie in the ordinary scalar factor.

When one of $g,h$ is orthogonal to the scalar factor, approximate the four inputs $g,h,\bar g,\bar h$ successively by finite sums from the four-slot list, retaining their means. The approximation here concerns the scalar product integral in triangular mean, as controlled by the supremum of the omitted coefficients. It does not require that the entire orthogonal list span $L^2(X)$. The centered input has no constant component. Terms containing other constant components vanish by proper marginal independence. For the remaining four nonconstant slots, either the table is empty outside negligible samples or the coefficient in the orthogonal position is zero by the preceding argument. Consequently
$$
 \mathbb E_{t,t'}|\langle V(t),V(t')\rangle|=o(1).
$$
Expansion of the squared norm gives $d_N(V)\to0$.

For the projected inputs use the connected compact affine model in §57. Approximate each separately by finite sums of averaged characters. The $L^2$ error in one input costs at most its norm times the fixed bound of the other one. Choose common admissible times for finitely many orbits and restrict to finitely many pairs of cosets up to a small measure error. On these pairs the possible product characters have rationalized frequencies
$$
 s_j^2 v+s_k^2 w,\qquad s_l=P_l/P_i
$$
for finitely many fixed $v,w$. The vector is affine in $s_j^2$ by the Pythagorean identity. Every nonconstant expression is injective in the slope $n/m$ on $(0,1)$, for all three choices of anchor. With scalar amplitudes bounded by $C$, its averaged squared norm is bounded by $C^2\sum_u p_u^2$, where $p_u$ is the mass of slope $u$. This is $O(C^2/N)$. The constant-frequency possibilities span a fixed finite-dimensional space on the cover. Projection to the quotient contracts the error. It follows that for any $\eta>0$ a fixed finite-rank orthogonal projection $P$ gives
$$
 \limsup_N d_N((1-P)V)\le\eta .
$$
The coefficients of $PV$ against a basis of its range are approximable in ordinary mean by finite ratio tests, using the scalar theorem and $L^2$ truncation of each basis vector. A common finite quotient suffices for the finitely many coefficients. Projection of their approximating vector to the closed ball of radius $\|g\|_\infty\|h\|_\infty$ cannot increase the error. This proves both the uniform approximation and convergence with each fixed finite ratio weight.

## General base with the stated hypothesis

For a typical fibre let $H_c$ be as in §56, and coinduce the fibre action of $H_c$ to $D$. The check of mixing in that section uses a single subsequence for a countable dense algebra and all fixed rational shifts. In a cylinder product, a centered test at coordinate $u$ must meet some coordinate $v$ of the other product. Conditional independence then bounds the contribution by the single-fibre test at ratio $r/r'$ times the fixed shift $s_u/s_v$. The subsequential squared-correlation estimate rules out spectral mass in any pretentious coset by finite-cell concentration, hence gives $M(\cdot\mid\mathbf 0)$ for the coinduction. No common subsequence is needed for uncountably many finite quotient maps.

When $s_j(t)\in t_jH_c$, position $j$ in the coinduced system can use the test $T_{1/s_u}g$ restricted to $X_b$ at coordinate $u=t_j^{-1}H_c$, where $s_u$ represents $u$ and $s_1=1$. Its translate is exactly $T_{s_j(t)}g$ on the identity coordinate. This follows by substitution in the coinduction formula. The check for $h$ is identical and the two chosen coordinates can coincide. On finitely many coset pairs, the coinduced approximation can be restricted to each pair using the freedom of the weights. The coset indicators are approximable in ordinary mean by finite quotient tests. Truncating the tail and combining the approximants on disjoint label cells preserves the bound. This proves the two assertions on each typical fibre. The squared Cauchy differences for a fixed finite ratio weight are bounded, so integration gives global norm convergence.

The finite-quotient assertion after integrating over fibres is subtler. Duality gives
$$
 d_N(R)=\sup_{\|e\|\le1}\mathbb E_t|\langle R(t),e\rangle|.
$$
Normalize both input bounds to one. In $K_b(t,t')=\langle V_b(t),V_b(t')\rangle$, replacing a vector by its bounded approximant costs at most the $d_N$ error in product triangular mean, by fixing the other sample. Every fixed finite collection of typical Gram arrays therefore has a limiting joint law. For $K=\int K_b\,d\beta$, estimate the empirical mean of $L$ independent samples of $b$. Its expected squared error in product triangular mean is at most $1/L$. This error has a limit for almost every fixed sample list since expansion uses only pairs of Gram arrays and bounded convergence. Hence some fixed sample list has limiting error at most $2/L$. Approximate that list by functions on a common finite quotient. This avoids any assumption of a common quotient for almost every fibre.

For a finite quotient partition let $P_N$ be conditional averaging in $t$. The Gram array of $(1-P_N)V$ is obtained from $K$ by applying $1-P_N$ in both variables. This kills a function of the two cell labels and multiplies its $L^1$ error by at most four. Therefore a limiting upper error $\eta$ gives
$$
 \limsup_N d_N((1-P_N)V)^2\le4\eta .
$$
Cell means on every cell of positive limiting probability converge strongly by the already proved convergence with the cell indicator weight. The remaining cells are negligible. Their limits may be assigned zero. This yields fixed approximating vectors for the full space.

For the replacement assertion the relevant field is the **scalar** least factor in §56. Orthogonality in one input implies vanishing of $\mathbb E_t|\langle V(t),e\rangle|$ for each fixed $e$, by that scalar theorem and truncation. Projection onto a finite approximating span costs at most the uniform error on the orthogonal remainder. A finite net of the projected ball gives uniform vanishing. Conversely arbitrary bounded weights detect the scalar mean absolute value for any fixed bounded third test, hence scalar mean square by boundedness. This proves minimality in each input and does not identify the stronger conditional error factor with the scalar one.

## Primitive and nonprimitive sampling

The parity event $v_2(P_1/P_3)>0$ is exactly opposite parity of the coprime reduction. For odd-odd parameters both valuations equal one. This event is approximable by finite quotient tests after truncating the valuation, so the two conditioned laws exist and are independent of fixed slope intervals. Bounded Jordan regions follow by approximation in coordinates $(m,n/m)$. Möbius inversion applies because the arrays and the conditioning event are invariant under common dilation. Its tail after area normalization is $O(\sum_{d>D}d^{-2})$.

Among coprime pairs the three permissible residue classes modulo two have equal mass. The odd-odd change of variables $((m+n)/2,(m-n)/2)$ is a bijection to primitive opposite-parity pairs in the transformed region. Its direct substitution interchanges the legs and divides all three forms by two. Consequently, if $\nu$ and $\nu'$ are the opposite-parity law and its exchange of legs, the original triangle gives $(2\nu+\nu')/3$. Uniform primitive triples with both orders and hypotenuse at most $R$ instead give $(\nu+\nu')/2$. A linear count $cR+o(R)$ for primitive triples yields $cR\log R+o(R\log R)$ after summation over dilations. For fixed $L$ the part with dilation $>R/L$ costs $O(R(1+\log L))$. Take $R$ large first and then $L$ large to obtain the same law for all triples. Both mixtures have the same zero mean-square tests since both weights are positive.

I found no necessary amendment to §61 on these hypotheses. In particular the finite quotient approximation is for weighted averages in the displayed norm. It does not give mean-square approximation of the whole $L^2(X)$-valued array point by point.
