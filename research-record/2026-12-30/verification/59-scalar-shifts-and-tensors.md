# Euler shifts, projective lifts and invariant tensor contraction

Verification, 2026-12-30 05:40 UTC. The local coupling is covered by note 58. The clarified multiplier estimate now at lines 165–174 of scalar-local.tex gives the required bounded density before multiplication by $p$.

## Common drift and joins

For $s=2u/(1+u^2)$ and $t=(1-u^2)/(1+u^2)$ there are two simple zeros and $\rho_3(p)$ simple poles in $\mathbb P^1(\mathbb F_p)$ at odd primes. Conditional on a particular such residue, the absolute valuation has distribution
\[
   \Pr(k=j)=(1-1/p)p^{1-j}\qquad(j\ge1).
\]
Thus the unconditional mean is $(2-\rho_3(p))p/(p^2-1)$, and the second moment is $O(1/p)$. The centering in scalar-shifts.tex is common to both legs and has summable error. At 2 only one local variable is involved, so its centering is immaterial here.

For every pretentious spectral character the finite-place unit part is a finite product. On passing its conductor primes the residual angles in the spectral formula coincide with those used in the concentration lemma. The latter lemma for each numerator and the common denominator transfers to the triangular restriction by a bounded factor. It gives vanishing tails in the successive mean-square limit after applying the prescribed centering up to $N^{1/10}$. The limiting centered series converges by the variance bound, independence and summable deterministic error. The finite truncations are continuous into $L^2(\sigma)$ off the finitely many local and real singular directions by bounded convergence. This proves joint weak convergence with the slopes. The reverse Fatou argument over $\sigma$ uses the bound four on squared exponential errors and does not require uniform conductors.

For the reference draw the ratio of the two centered finite multipliers is the exact uncentered multiplier of $l_i(n/m)/s_N^0$ since the centers agree. Its limit agrees with the product for $d_i$. Convergence of bounded functions in $L^2$ of maximal spectral type gives strong convergence on every vector by absolute continuity and truncation of the Radon–Nikodym derivative, and likewise for the inverses. This justifies passage to invertible positive operators preserving one. A further subsequence for the drift pair $(T_{s_N^0}u,u)$ gives a joining independent of the coupled slope, since $s_N^0$ is deterministic at this point. In testing against fixed bounded products, the errors of strong replacement are measured using the unchanged marginals. The joining convergence works for bounded measurable tests by the same fixed marginals. Thus the subsequential law claimed in the lemma follows.

The simultaneous action of the shifts on any joining of two copies of $A$ is determined by its action on the two coordinates. This also proves preservation of the invariant factor by passing to strong limits on bounded product tests, which are dense. The formula for the resulting sum or difference of Euler parameters is needed only as a spectral identity on $A$. Its composition identity on the joining and on typical components then follows from their given marginals. This distinction avoids choosing a new reference draw for a spectral type depending on the component. For any later coupling of finitely many slopes with absolutely continuous individual laws, convergence on $A$ of each of the finitely many individual differences holds simultaneously almost surely. The product formula on those coordinates then gives equality of the resulting transformations whenever the parameters agree. This remains valid after fixing a typical component first, since its two marginals are the original ergodic system.

## The projective criterion

A commuting operator on a finite-rank bundle that covers the identity commutes with all bounded base multipliers. Using a measurable orthonormal frame and testing on measurable sets makes it a bounded field of operators, with a common pointwise bound from rational linear combinations. On an irreducible bundle any such commuting endomorphism is scalar, by applying spectral projections to its self-adjoint parts and then ergodicity. Hence two unitary lifts of a fixed base transformation on the same irreducible differ by a constant scalar. On the ordinary Hilbert tensor product, $V\otimes\bar V$ is independent of this ambiguity. This is an ordinary Hilbert tensor product, distinct from the fibrewise tensor used later in the proof.

For the output law of the graph, three independent lifts compose to a lift over the sum. Two conditional realizations with the same sum give the same base transformation by the marginal product identities above. Their ordinary tensor lifts therefore agree almost surely. This proves a measurable dependence on the sum, since the unitary group in the strong topology on a separable Hilbert space is standard Borel. On the set where the sum density relative to $m_0$ is positive, the corresponding translation argument compares conditional realizations at $c$ and $c+j(q)$. Both laws on the overlap are absolutely continuous relative to the original sum law after restricting and normalizing, by nonsingularity and positivity of the density there. Hence equivariance holds simultaneously for countably many $q$. The unitary criterion gives pretentious spectrum on $U\otimes\bar U$. If $\sigma$ is a maximal probability type on $U$, the image of $\sigma\otimes\sigma$ by quotient is a maximal type of this tensor, by testing a countable dense family of elementary tensors. Fubini then places $\sigma$ on a single coset.

For a pair of slots the subtracted reference cancels when two draws are differenced. Each draw thus uses $s,t,s/t$ or an inverse. Every one of $s,t,s/t$ has all sufficiently large positive valuations available at each prime, by approaching a simple zero in the local field. Their differences have full support, including at 2. For large primes and nonzero valuations, the conditional unit is uniform by the simple zeros or poles. On valuation zero the projective preimage count at $z\ne0$ for $s,t$ is $1+(\frac{1-z^2}p)$, including $z=-1$ for $t$ via the point at infinity. For a nontrivial multiplicative character $\psi$, the nonconstant part of the Fourier sum vanishes by parity when $\psi(-1)=-1$. Otherwise write $\psi=\psi_0^2$ and substitute $w=z^2$. This gives two Jacobi sums against the quadratic character, with first characters $\psi_0$ and $\psi_0(\frac{\cdot}p)$, both nontrivial. The normalized bound is $O(p^{-1/2})$.

The critical points in the unit charts are $\pm1$ for $s$, $0,\infty$ for $t$ and the roots of $1+u^2$ for $s/t$, all simple in odd characteristic. Lifting from precision $\lceil a/2\rceil$ for conductor $p^a$ therefore costs $O(p^{-\lfloor a/2\rfloor})$. The sixth-power sums at each conductor $a\ge2$ are bounded by $O(p^{a-6\lfloor a/2\rfloor})$, hence summable over $a$ with total $O(p^{-3})$. The conductor-one bound contributes $O(p^{-2})$. With eight draws, Parseval and the product martingale therefore give absolute continuity. Restricting slopes of positive measure preserves it.

In the new valuation law one difference has characteristic function $|\mathbb E e^{i\theta v}|^2\ge0$. The masses at both $\pm1$ are at least $(2-o(1))/p$ from combining a valuation one draw and a valuation zero draw. The fourth power is therefore bounded by $\exp[-6(1-\cos\theta)/p]$ for all sufficiently large $p$, with room in the constant. The expected absolute valuation is $O(1/p)$. These are enough for the estimate on the finite-block convolution kernel in the proof of the earlier Euler character lemma. Full support suffices for the reference translations. This verifies the second case of the projective criterion.

## Reduction to commutation

The partial trace of the tensor rank-one projection transforms by the two remaining adjoint cocycles because the third one is unitary. In the measurable irreducible decompositions, any nonzero component of this partial trace gives a fibrewise intertwiner between the conjugate second representation and the first. The two squared operators commute and cover the identity, hence are scalar by irreducibility. Their nonzero common singular value gives a unitary after rescaling. Nonvanishing of a component on a positive-measure set of slopes permits two independent draws from that set. In fixed measurable frames an intertwiner $J$ on the shifted bundles becomes $L_{-d_i}J L_{d_j}$ on the original bundles, covering the shift $d_j-d_i$. Composition with the inverse of the other draw in both orders gives exactly the differences needed in the projective criterion. Conjugating a representation simply conjugates its coset. Thus the partial trace has its two factors in the asserted $H_i,H_j$.

For a unitary $M$ commuting in slot $Y$ with the two reduced densities of a fixed tensor $a$, applying $M_Y$ leaves the $XY$ and $YZ$ marginals unchanged. The finite-dimensional Schmidt decomposition therefore gives unitary $M_Z,M_X$ on the respective unused spaces with $M_Xa=M_Ya=M_Za$. Since actions on distinct slots commute, applying $M_i^*M_j^*$ to $M_i a=M_j a$ proves the corresponding adjoint identity. This proof needs no simplicity of the squared singular values.

The graph with the three distinguished edges removed is connected. A small component after this deletion would be a tree of boundary at least three, and with only three available edges it would have to be a single vertex. The distinguished edges are disjoint. One can therefore move each insertion from its positive endpoint to the positive free end along ordinary edges, passing each pairing by the adjoint identity. If a path goes through an endpoint of the other marked edge, that insertion acts in the unused slot and commutes with the move. The first move leaves just a unitary on the open end. The second move contributes another unitary there, and composition on this open slot preserves the norm. The unmodified contraction has trace $[G,a]$ and hence Hilbert–Schmidt norm at least $|[G,a]|/\sqrt{\dim E_X}$. Compactness of the finite-dimensional spheres and unitary groups proves the uniform perturbation assertion at each positive lower bound for $|[G,a]|$.

## The measurable contraction

Choose a support point of the distribution of the $L^2$ tensor sections. The set of sections of pointwise norm one is closed in $L^2$, for example by an almost everywhere subsequential limit. A countable union over allowed graphs and positive rational thresholds yields one graph and a set of base points of positive measure where the full contraction exceeds that threshold. Only after that choice must the errors be fixed. The $L^2$ maps $\theta\mapsto a^0\circ S_{d_i(\theta)}$ are measurable in separable spaces, so refining to a small-diameter set for both retains positive slope measure.

The base functions of the adjoint frames and of $a^0$ have pretentious spectrum because the two base coordinates of $\Omega$ have the original marginals and generate it. The adjoint sections themselves have support in finitely many cosets by the definition of $H_Y$. Approximate invariance in the base and adjoint representations thus gives
\[
 \|A_Y(q,w)B_l(w)-B_l(w)A_Y(q,w)\|_{L^2_w}
 \le\|B_l\circ T_q-B_l\|_2
       +\|\operatorname{Ad}(U_Y)_q B_l-B_l\|_2.
\]

Write $b_{i,v}=\lambda_v+d_i(\theta_v)$ with $\lambda_v$ the coordinate of $z_v/z_{v_0}$. For a leg this is the log, unit and valuation data of its local root divided by $z_{v_0}$, minus the one common reference. An ordinary edge has equal endpoint data. On a special edge $b_+=b_-+j(q)$ in slot $Y$. Traversing a connecting path expresses $\lambda_v$ as the indicated differences, with $\pm j(q)$ as needed. Each step moves $a^0$ by less than $\epsilon$ in $L^2$ by simultaneous closeness on the selected slopes and near invariance under $q$. The triangle inequality gives the claimed bound after a path of bounded graph-dependent length.

The pairing inserts $M(w)=A_Y(q,S_{b_-}w)$ at the positive endpoint. Writing $z=S_{b_-}w$ and using cocycle order,
\[
 A_Y(q,z)A_Y(r,T_q z)
   =A_Y(qr,z)
   =A_Y(r,z)A_Y(q,T_r z).
\]
This is the required covariance. At the negative endpoint before conjugation each reduced density expands in the shifted $H_Y$ frame with bounded Hilbert–Schmidt coefficients since the density itself has Hilbert–Schmidt norm at most one. The preceding commutator estimate at $z$ gives the required $L^2$ error by invariance of the measure under the shift. A union bound over the fixed graph and Chebyshev's inequality preserve positive measure for the pointwise nonzero contraction. The error bounds are uniform over all admissible coupled configurations outside the individual exceptions, so any dependence between the slope coordinates is harmless.

The open contraction intertwines the two shifted copies of $U_X$ because the negative tensor is conjugated. Its invariant norm is positive by ergodicity and the positive-measure test. By irreducibility it normalizes to a unitary. On shifting back its covered transformation is $S_{b_{X,-}-b_{X,+}}$. The common reference cancels and this is exactly the output $x_-/x_+$. All constructions use finitely many measurable data, and the normalizer can be read from the integrated norm. The first projective criterion thus applies.

**Conclusion.** I find no failing implication in the two audited sections. The argument gives the coset condition for the first leg on every typical component carrying a measurable nonzero family on a positive-measure set of slopes. The subsequent use for a scalar joining is a separate step.


## Sources at 05:42 UTC

```text
13cd0d8075e6c881a8a958956aeffc61a966e8b9a2b35bd605f44c0222eae2d3  exploration/lead-dec30/scalar-local.tex
8987c1d5185b4846435fab835b698add894fa607ddda895fc6523b0de78786e0  exploration/lead-dec30/scalar-shifts.tex
1b8dc591a55208b0b5b2fd876df896e819614c96e1c7dd83dddde6aedb692da9  exploration/lead-dec30/scalar-tensors.tex
```
