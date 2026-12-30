# Verification of the prime pairing and sigma-finite centre correction

Verification worker, 2026-12-30 04:42 UTC.

| Source under exploration/lead-dec30/ | SHA-256 |
| --- | --- |
| prime-pairing.tex | c0c17e3486051029a243abdd4fbce126edb53daf1858c8b7498b2fb69148b779 |
| relative-positions.tex | 8d4fc59508b74e86689a106d9f5259dfcd5614a0518d69041d900e655439b364 |
| centre-lift.tex | 2b6da4e63305dc3cfd26e6a3ab95b35c09125f4dbd6f72632019820480cd2fe0 |

**Conclusion.** The three arguments pass. The centre correction requires a free measure-preserving commuting action with a measurable fundamental domain and tightness of the induced actual action on the diagonal quotient for the leg laws. The new proof correctly works with sigma-finite measure and does not require ergodicity. The issue in applying it is establishing these hypotheses on the appropriate bundle of labels.

## Prime pairing

The ordinary atom lemma applied to each integer coordinate gives summable prime support for each fixed column, and hence for each row by skew-symmetry. The local limits and the \(O(1/p)\) bounds then give joint total variation convergence of both finite valuations and the indicated pairings. The two-scale construction first holds the second rational fixed at a finite law while taking the limit of the first. The matching on the prescribed finite valuation vector can depend only on that vector. Thus the conditional complementary Euler coordinates are independent of the prescribed data at the limit. For the two signs only the two marginal tail bounds are used at that step. They allow the same complementary Euler variables for both signs, which cancel on taking the difference. This justifies the asserted uniform tail bound with arbitrary initial coupling.

The greedy algorithm for edge weights saturates a vertex of every edge. Finite total weight would give a summable cover. After passing to a bipartite subgraph with arbitrarily large retained weight, independent activations have enough isolated active edges with probability bounded below by the stated variance and expectation estimates. On a single side each vertex uses disjoint primitive activation and sign variables. The flips for the second copy preserve the conditional distribution of these signs. In the instruction to condition on all variables other than the selected signs, the variables to condition on are the primitive randomness consisting of all activations, all residual draws and all unselected signs. The coordinates defined using the selected signs remain functions of them. The conditional constant term is the indicated sum of absolute values because the selected edges have disjoint endpoints. The fourth-moment induction with the two degrees \(d,d-1\) bounds the mixed term by twice the product of the scaled second moments. The lower probability estimate follows by Cauchy–Schwarz, contradicting the uniform tail bound.

Projecting off the span of the finite defects uses a right inverse on the image of the rational pairing map whose restriction on the image of that span lifts inside the span. The projected defects are then in the radical of the restricted pairing. The projected lattice has one common denominator since the image of the original lattice under the finite tuple of pairings is a subgroup of a finite-rank integer lattice. These details permit the preceding integral argument on the projected homomorphism. The single-variable tightness gives tightness of the projection corrections, which also preserves the coupled estimate by finite truncation. Pulling back the resulting subgroup gives the stated continuation to finite defect.


## Relative positions

A finite test set disjoint from all pretentious vector supports has average indicator translates converging to zero in norm, contradicting tightness of its images. Conversely, finite coverage up to small measure by nonzero level sets of pretentious vectors gives tightness via the spectral compact approximation. The equivalence survives disintegration by the measurable spectral projection and a countable fibrewise dense family. Composition preserves tightness for arbitrary couplings by truncating the intermediate image to a single fixed finite-measure set, then testing its entire image under the second map.

Pushforwards from pairs of finite-measure sets to the diagonal quotient have densities by countability of the common group coordinate. Applying the relative-position bound to two independent points from one reference set gives the required centre for most times. A product with any other test set then proves tightness after correcting by those centres. Because group elements are recovered as the quotient of two group coordinates on the same source point, this yields the claims about conjugates and coupled products. With \(V_q=b_q U_q\), commutation of \(V_q\) with the group gives
\[
 V_q V_t=b_t b_q U_q U_t=b_q b_t U_t U_q .
\]
This order gives the displayed commutator. At \(t=1/q\) both orders give tight products of centres and hence tight inverse corrections using the inverse-time laws.

## Abelian reduction

A finite coset list of positive probability yields a nonzero pretentious spectral vector on the quotient by the subgroup, by projecting a set from a single coordinate in the fundamental domain. The images of this set under actual maps still project injectively by equivariance. A positive finite-measure level subset of the spectral vector in one fixed coordinate gives a test set whose actual images stay in finite coset lists on average, while its corrected images have tight group coordinates. Recovering the coset of the centre from those two lists proves sufficiency without using ergodicity.

Two successive tight truncations on one set and then its containing set give uniform finite lists for commutators of all good centres and their inverses. In particular \(U_q\) commutes with \(b_q\), justifying the inverse convention. Taking finitely many witnesses for all the commutators produces the normal subgroup with conjugations restricted to a finite family on those generators. Removing representatives of these conjugations gives the class-two subgroup whose derived group is finitely generated. The preceding criterion makes it sufficient.

The tensor lemma is the argument of note 24. The corrected twist on a test supported on a finite-measure set is determined by applying the corrected true action to the lift of the support, then reading the new first coordinate in the chosen coset section. This suffices to prove the mean-square bound for the twists by density. The character estimates then use the same local lifting as in note 32. Applying the prime pairing to the centres modulo the derived group, replacing centres by the finite-defect approximation, and taking the inverse image of the isotropic subgroup kills its commutators modulo the finite torsion in the original derived group. Reapplying the twist argument there gives tight errors for arbitrary lifts, since the new derived group is finite.

