# Stationary bases with a locally parametrized pretentious factor

Verification worker, 2026-12-30 06:44 UTC. I checked the 542-line draft of scalar-local-stationary. I found no gap assuming the preceding stationary, scalar tensor and lifting results. In particular the two-component recurrence proof works with a separate correction on each chosen component.

## Compact extension

For an ergodic base \(B\), each positive coset summand is rank one over \(A=\mathcal P(B)\). A phase generating a summand is available because the union of the fibre supports of countably many bounded generators is invariant and has positive measure. Products and conjugates establish the group structure on the positive cosets. The kernel of the closure over \(G\) acts by constant phases on each summand, by ergodicity. Convergence of all phases gives strong convergence and strong convergence of inverses. The kernel is consequently compact in its original topology.

The centred convergence argument applies to the finite sum of weighted maximal spectral measures of the countably many twisted summands, since only spectral support and scalar multipliers are used. A simultaneous subsequence also gives convergence of each twist. The projections therefore contain the ratios of almost every limiting local first squared ratio against a fixed typical one. The ratio law is absolutely continuous for Haar measure on \(G\), giving openness by the difference-set theorem and surjectivity by density. The quotient map is proper by compactness of the kernel. A proper closed subgroup of the dual of the coset group has a nontrivial annihilator. The corresponding summand would carry a representation of \(G\) and have pretentious spectrum, a contradiction.

Relative independence of the three \(C=\mathcal H(B)\) observations over their three \(A\)-points determines both random lifts jointly. For the first lift divide the sampled generating phase by the same phase evaluated at the reference lift of the third point. This is a kernel character. For the second lift do the same. Conditional on the local parameters and the entire third point, the numerator phases are independent with conditional mean zero for each nontrivial character. This proves Haar independence simultaneously, with measurable reference lifts.


## Invariant domain and descent

The conditional tensor for an invariant indicator on the relative triple has norm at most one because the law above the three \(A\)-points is a product. The averaged one-slot partial trace has trace at most one, and projection to eigenvalues greater than \(1/n\) is an invariant finite-rank module. The integrated squared contraction identity justifies projecting the tensor on the increasing spans of these modules in the three slots. Projecting off \(C\) in the first position still produces a finite-rank invariant module over \(A\). The original drift joining is now \(u\mapsto(R_{a^0}u,u)\) and is ergodic. The first unshifted module is hence measured with its original spectrum. The invariant unit tensor theorem excludes any nonzero such projected tensor. This supplies exactly the first-slot measurability used in the duplication.

The first-slot duplicate can use its original \(B\)-law given the common \(C\)-point. The conditional probability of the positive domain given the two first observations depends only on this common point, therefore is positive almost everywhere by ergodicity. The stationary descent argument then yields an unrestricted difference transfer on \(B\times_C B\). Additivity over the relative cube follows from homogeneous vanishing, and a measurable anchor gives the correction. On the resulting \(C\)-triple the two lifts and the initial point parametrize the full law. For fixed lifts any positive domain in the initial point is conull.

In the resulting quotient identity the stabilizer of the class in the compact kernel has positive Haar measure and is open. After dividing by it the remaining finite cover is locally trivial. For small boxes the branches of the two lifts agree exactly with translations by the identity branch of \(x+y\), by local uniqueness. The four-pair identity and rational linear extension apply to these chart functions. Density of the rational lifts in the finite cover propagates the local identity, making the class constant across all lifts. Borel inversion of the transfer operator and the uniform kernel shift then give the relative-square transfer over \(A\), completing the signed descent.


## Scalar mean square

Each typical component of \(B^2\) is a joining of the original ergodic marginals. Its pretentious factor is the restriction of the global one, by spectral disintegration for countably many dense tests. The image of \(\widehat G\) in \(\widehat D\) is Borel by injectivity. Spectral support there passes to these components, and the extension gives strong limits of rational-time unitaries with their inverses. They are Koopman automorphisms. The signed argument therefore applies on every component in a positive measurable limsup set after null exclusions.

Under the component law the two \(B\)-points given both \(C\)-points have the original product of conditional laws. The component parameter already belongs to the diagonal kernel invariants. Simultaneous kernel shifts preserve each chosen component first for a countable dense subgroup. Invariance then extends by approximation on products with the original marginals. The same argument gives continuity on the components and fixes the restricted pretentious factor pointwise. Duplicating one \(B\)-point over its \(C\)-point now gives full descent to \(C\).

The map \(T_d\times I\) preserves the measure on components. A positive return gives two good components related by \(T_e\times I\) with \(e\ne1\). For any kernel element \(k\), write \(Z^{(k)}=\rho(k)Z-Z\). Simultaneous rotation cancels the pretentious terms in the representations of \(\Delta Z\) on each component. Transferring the second identity to the first component and subtracting, the cocycle law shows that subtracting \(Z^{(k)}_e\) and dividing by \(e^2-1\) gives a transfer for \(Z^{(k)}\) in the first coordinate. Its marginal is the original ergodic law. Only two corrections were selected, and no disintegration of correction choices was required.


## Source at 06:45 UTC

```text
4100b52c605fd380315fcdff77cdb5df416a56cce4a9d67004371d7619fad2a2  exploration/lead-dec30/scalar-local-stationary.tex
```
