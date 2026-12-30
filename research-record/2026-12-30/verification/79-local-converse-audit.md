# Four slopes and the local affine criterion

Verification worker, 2026-12-30 06:40 UTC. I checked the 438-line local converse against the corrected local example. I found no gap under the stated hypotheses, including ergodicity of the base, strong continuity on the finite product of local square groups, fixed positive-density grids and sectors, and the freeness assumption for the full signed converse. This checks the local argument conditional on the earlier stationary and untwisting results.

## Slopes

The central algebraic conclusion is valid even for an abstract vector space of cohomology classes. The good slopes must have positive additive Haar measure. This comes from the noncritical projective charts of the rational map
\(r\mapsto4r^2/(1+r^2)^2\) at every one of finitely many places. Its critical points, zeros, and poles form a finite set, and the limiting fixed-grid and sector law is dominated by a constant times unrestricted sampling. The exceptional directions therefore have zero measure. In particular one need not use any density theorem on a space of cohomology classes.

The additive Haar measure on the product is doubling in the maximum metric. At a good density point \(a_0\) choose the same sufficiently small scale at each place. The elements of \(G\) and their sums in the two boxes about \(a_0\) and \(1-a_0\) stay in \(G\), since it is open. For each fixed \(x\) in the first enlarged box the inverse transformation \(a\mapsto x/a-x\) has uniformly bounded local Jacobians. The set of bad \(y\) thus has measure \(o(|W|)\) uniformly. Translation preserves that bound for each of the four tests. Their intersection is nonempty, giving the common increments on a fixed box. The common increment is additive on triples remaining in the box. Local extension by real subdivision and separately by dilation on finite-place additive subgroups gives a unique rational linear map. Scaling by rational squares near one fixes the constant and weak approximation extends the relation over \(G\). Differences near one span the whole additive ring.


## Symmetric measurable defect

The almost-everywhere homomorphism correction works for any Polish target. The subgroup of good translations has full Haar measure, hence equals the entire domain. Laws under an equivalent probability detect its uniquely determined point masses measurably.

At a typical base point the displayed unitary operator identity has the stated sign. The phase is
\(c(t,x)+c(r,x+t)=c(t,r)+c(t+r,x)\) by symmetry and the cocycle identity. The compact group \(D_L\) is central in its centralizer. Properness of quotient by this compact group follows directly by lifting convergent sequences locally and extracting a convergent subsequence of the remaining compact factors. This gives local compactness of the pullback extension. Its commutator is continuous in the pair of images in \(H\) by centrality and openness. Symmetry gives almost-everywhere triviality and hence triviality everywhere.

In the dual exact sequence the kernel \(\widehat H\) is divisible. Thus the compatible factorial lifts exist and give an additive section on \(\mathbb Q\), continuous in its discrete topology. Evaluation on this section is a retraction, and applying it to \(U_tU_r=D_{c(t,r)}U_{t+r}\) gives \(b(t)+b(r)-b(t+r)=c(t,r)\). No measurable choice of extensions or characters is needed. The difference operator on \(L^0(H,L)\) is continuous because each argument has an absolutely continuous law under the equivalent product probability. After quotienting by the closed kernel it admits Borel inversion. Nested open balls meeting the coset give a Borel lift through the quotient by completeness and closedness. Fubini yields the required joint choice.


The group of rational-time cocycles is closed in the countable product of the coefficient space. The image of \(\partial\) is Borel by injectivity and Borel inversion, enough for constructing \(c(t,r)\). Replacing \(J-\partial b\) by its continuous additive version preserves its cohomology class at every argument since the conull agreement set generates \(H\) by differences. The formula
\(\Phi_{ad}(t)=\rho(a)\Phi_d(t)+\Phi_a(dt)\)
turns into the left cocycle law for \(C_a(t)=\Phi_a(a^{-1}t)\). The action on the compact-open homomorphism group is continuous, permitting the semidirect product argument. Rational linearity of \(J_0\) and injectivity of \(\partial\) identify \(\Phi_{\tau(q)}(1)\) exactly.

## Conditional limits and converse

For matched mean square one uses two independent initial points. Independence of their pair from the parameter survives the weak star passage by the fixed marginals and tight parameter laws. Continuous maps of the parameter into bounded functions in \(L^1\) can be approximated on compact parameter sets by finite continuous partitions of unity. The error control is valid even though the solenoid displacement depends on the two initial points. This verifies both the integral and the conditional affine law. A nonzero first Fourier coefficient for a positive set of slope parameters gives a transfer for the difference cocycle on a positive invariant subset of the independent square by the stationary atom result. The independent-square untwisting lemma and base ergodicity give the transfer on the whole base for each such parameter. This is precisely the measurable good set used in the slope argument.

After correction a matched coefficient can be isolated by its partners for every sample, by the exact identity \(s^2+t^2=1\). Fixing one parameter in the support and using the transported conjugate as a partner gives strict detection there. Continuity preserves positive mean square on a neighbourhood of that parameter. Signed detection uses the additional freeness hypothesis, which recovers the entire parameter and base point from either of the two opposite observations. No freeness is needed for scalar mean square.


## Source at 06:40 UTC

```text
520d7765e767582e43dd1498f1ec15ca240eb75cc06d90008428961cdcc7e336  exploration/lead-dec30/scalar-local-converse.tex
a86cd4725eda0346189499f5420fa6dc43ac5cb93d6153a99ec0f0ede7eed85f  exploration/lead-dec30/scalar-places.tex
```
