# Infinite unit increments and finite-kernel descent

Verification worker, 2026-12-30 07:08 UTC.

I checked both drafts below, using the main manuscript for the drift, unitary and invariant-transfer inputs. I found no gap in either new argument. The following are the places where the quantifiers, operator bounds, or choice of reference matter.

## Four marginals and two independent ends

At an odd prime outside a fixed finite list, the projective parameter maps bijectively to signed unit solutions of the conic on the corresponding residue subset. On each residue ball the derivative of the square of the first leg is a unit. In the chart where the slope is finite, the relevant numerator factors are the slope and \(1-r^2\). All zeros of these and poles of the map are excluded. The infinity residue is excluded already by the unit condition. Every admissible squared pair has four signed lifts, with Haar higher digits in the squared variable. Thus it gives the claimed independent sign model.

For \(h\ne0\) in the residue field the correspondence
\[
 z=x+y+h,\qquad u=(x+h)/z,\qquad v=x/z
\]
has inverse \(z=h/(u-v),\,x=vz,\,y=(1-u)z\). All quantities specified to be squares are nonzero. For a mixed pair \(x,u\), \(v=xu/(x+h)\) is automatically a square. The extra condition on \(1-v\) is equivalent to \((x+h)/x-u\in Q\), a difference test after an injective reparametrization of \(x\). For \(x,v\) the corresponding test is \(x/(x+h)-v\in Q\). Both tests exclude exactly the zero differences and the wrong square class. Swapping \(x,y\) acts by \((u,v)\mapsto(1-v,1-u)\). This verifies the pairwise edge descriptions needed for the four simultaneous marginal corrections. When \(h=0\), the two proportions agree, so one uses only the edge test on \(x,y\), as the other marginals are already exact.

All three-root sums are nondegenerate in the indicated ranges. The character matrix of a difference has diagonal Gram entries \(p-1\), off-diagonal entries \(-1\), hence norm \(\sqrt p\). Restriction to any two vertex sets is a contraction on each side. The actual marginal densities are uniformly \(1+O(p^{-1/2})\). For two vectors of mean zero under those marginals, the unweighted means are each \(O(p^{-1/2})\) times the weighted norms. Hence the constant matrix part contributes \(O(p^{-1})\) after normalization. This gives the required off-constant operator norm for every pair used in the correction. If \(r_a\) is the initial marginal error relative to uniform, its mean for the initial marginal is \(\int r_a^2=O(1/p)\) and its norm is \(O(p^{-1/2})\). Its conditional expectation given any other coordinate therefore has norm \(O(1/p)\). The correction removes the self term through \((1+r_a)(1-r_a)\). The new densities stay uniformly bounded above and below and have \(L^2\) errors \(O(1/p)\), enough for a product comparison. Independent higher digits preserve the estimates and each individual slope proportion receives uniform higher digits. The four-step kernel is \(PP^*PP^*\) in a suitable convention and on the complement of constants has Hilbert–Schmidt norm \(O(p^{-3/2})\).

For a fixed increment \(h\), a sampled collision of increments uses only a Borel equality event. It has high probability also under the independent end law because of the product estimates. Fubini then gives a fixed value of mass above \(1/2\), with no disintegration into points of the cohomology quotient. The Borel sample-list choice for almost every \(h\) follows by first testing membership in the high-mass class by integration in a second independent sample. No measurability of a quotient selector is used.

## Additivity and extension

The marginal of the sampled starting point when averaging \(k\) at fixed \(h\) is close to uniform with the summable squared error required. For \(x\in Q_h\) the linear term of the expansion of the reciprocal is controlled by
\[
\sum_{k:x+h+k\in Q}(N_{h,k}-M_h)
  = \sum_{x'\in Q_h}(|Q\cap(Q+x-x')|-|Q|^2/p)=O(p).
\]
Here one term is \(O(p)\) and the others \(O(1)\). The quadratic remainder is \(O(p^{-2})\) per generic \(k\), \(O(1/p)\) at each exception. These bounds hold also at \(h=0\). Permuting the three points preserves their conditional uniform law with the increments transformed by a unimodular integer matrix. The additivity test follows by a union bound. The correction using \(t,t+r\) is valid at every fixed \(h\) since both \((t,r)\) and \((t+h,r)\) have product Haar law and the two ends \(t,t+r\) are independent. A compact good set of measure above \(1/2\) gives the all-point representative by differences. For the final \(x,x+h\) coupling the one-step Hilbert–Schmidt error is \(O(p^{-1/2})\). The two-step error is \(O(1/p)\), so the infinite product estimate is valid only after that iteration. Both endpoints have exact uniform marginals on \(Q\) by square-unit transitivity. In particular the argument forcing equivariance compares a constant value on a large subset of \(Q\) at these endpoints and obtains vanishing on a large subset of \(R\). This step does not require \(Q\) to have positive measure in \(R\).

## Descent

I checked that the finite extension and transfer are exactly those of the preceding theorem. Correcting \(Z\) changes the triple by a coboundary. The projection of the transfer descends to any remaining positive invariant domain by stationary homogeneous vanishing. Conditional independence of the lifts of the two legs is realized by the extra uniform \(k\). The expression \(\widehat y\) cancels at fixed realizations of \((\widehat w,\widehat y)\). Restricting to a small ball of indicators in \(L^2\) ensures a common positive pairwise overlap and Fubini allows one fixed good reference, since the transfer identity holds for each slope outside a single null set. The invariant domain conditional probability on \(\widehat w\) is constant by ergodicity. This proves the asserted equality in the quotient for all remaining slopes.

The common drift coupling can incorporate the direct sum of the finitely many twisted coset representations, all of which have pretentious spectrum. After a simultaneous subsequence in the finitely many scalar twists the limits act as a unitary and its inverse in the strong topology on the full \(Y\). Consequently these lifts are in the specified closure on \(Y\). The homomorphism of \(U_\infty\) into unitaries on \(A\) is strongly continuous by dominated convergence for each vector's spectral measure. At one valuation vector the three-slope convolution provides a positive Haar set with lifts, using absolute continuity and disintegration as in the draft. Differences have the required spectral formula since a fixed maximal spectral type suffices for all convergent products used in a comparison. The subgroup of such differences generates an open subgroup. The quotient by the finite kernel has Borel inverse on its image, hence the local lift is available and is multiplicative sufficiently close to the identity. After the small-ball restriction on the two given lifts there is no ambiguity when a shift difference lies in the specified tail.

The equivariance criterion is a direct instance of the Euler unitary criterion. A lift satisfying the specified identity is unique up to the pointwise stabilizer of the image, since each action \(m_c\) is surjective. The test is Borel using Haar-almost-everywhere equality of additive maps and a Borel representative of \(L'\). The action of two such lifts on any coset annihilating the stabilizer agrees. The sum of three independent restricted slope-ratio laws is absolutely continuous with respect to \(m\). On the positive-density domain the resulting unitaries are a measurable function of the sum, by disintegration and uniqueness. Composition with \(T_q\) gives the required identities on every overlap by nonsingularity under \(j(q)\), for the designated rational lifts. A proper subgroup of \(K\) has a nontrivial annihilator in \(\Gamma_0\), a contradiction since its nonzero summand cannot have pretentious spectrum. In fact the same reasoning works for any fixed nonzero linear subrepresentation in the image.

At each individual place nonzero local derivatives allow an open coordinate \(a=s_v^2\), including at \(2\) by taking sufficiently small domains. The identity for the ratio is in the correct direction. Explicitly
\[
  \rho(X)L_v(h/a_0)=\rho(Y_1)L_v(h/b_0)
  \ \Longrightarrow\
  \rho(XY_1^{-1})L_v(t)=L_v((a_0/b_0)t).
\]
The local germ \(D_v(1+h)\zeta-\zeta\) is the same at all choices of typical point, though the radius of the local identity may differ. Extension to the whole additive field makes the equivariance valid for all \(t\) on one positive-measure slope set, as required. At rational times the formula follows from rational linearity on \(\mathbb Q_v\) and the span of the orbit of \(\zeta\).

For the tail comparison a favourable fibre exists by the conditional probability estimate, and the whole remaining product is in the local multiplicative neighbourhood. The additive maps obtained by pulling back the common derivative of \(\xi_1,\xi_2\) coincide by uniqueness, even on arbitrary smaller coordinate sets. Finite support vanishes by the one-place argument and torsion-freeness of \(M\). Multiplication by \(q^2\) after clearing denominators coincides modulo finite support with the action through the unit coordinates. For each deterministic sparse \(J\) the almost sure finite intersection with the randomly omitted set suffices, since the criterion concludes an unqualified equality \(L_J=0\). Applying that conclusion individually to the possibly random sparse omitted sets is then legitimate. This avoids a simultaneous almost-sure statement over uncountably many \(J\). The subsequent two independent favourable samples intersect in finitely many exceptional primes by the unconditional first Borel–Cantelli lemma and positive-density restriction.

Finally the covariance estimate gives \(\sum_{p:\Pr(F\mid E_p)\le0.9}1/p<\infty\). Resampling the two local variables over a shared outside tuple costs at most the sum of the two conditional failure probabilities. The lift at the changed \(t\) is a small unit lift, the changed \(s\) need not be small. Its valuation can nonetheless be isolated by subtracting the projected identity and removing the unit lift. For \(p/r\) the tuple of units at the two changed primes is adjusted as part of the full tail, while the congruence choice covers the exceptional finite list. Thus the lift of \(T_{p/r}\) fixes \(\zeta\) after raising to \(|K|\). The rational scalar \((p/r)^{2|K|}-1\) is nonzero. I found no hidden use of continuity of the quotient cohomology group.

## Sources at 07:09 UTC

```text
adde9785653b33ad04467a1138fd6ef5deff63d4268cbc02f73a7d058e059f63  exploration/lead-dec30/scalar-product-additive.tex
37399bef55e65483a9d6980a4892657d6ab22a6bd075929c20d3361b62c1d512  exploration/lead-dec30/scalar-kernel-descent.tex
```
