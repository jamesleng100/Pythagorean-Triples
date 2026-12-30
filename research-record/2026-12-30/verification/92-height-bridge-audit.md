# Individual real-height slopes and pullback to a real flow

Verification worker, 2026-12-30 07:10 UTC.

I checked the three cited drafts along with the restricted homogeneous-law and affine-centre inputs in the real-height cocycle section. I found no new gap. The main arithmetic dependencies are the earlier scalar unrestricted and clipped vector theorems. The notes below give the consistency checks.

## Full action and orbitwise criterion

The restricted deterministic homogeneous law on \(\widehat{\mathbb Z[1/S]}\) has a torsion term killed by \(48\). Applying it to every division of \(Y\) by \(n\) in the full solenoid removes this term since the torsion term at \(n\) is \(48\) times the one at \(48n\). The normalized real coordinates are compatible by the injectivity of the real embedding. The frequencies with denominators \(n\) exhaust \(\mathbb Q\). This proves the full homogeneous kernel assertion.

The restricted affine-centre lemma already uses the hypothesis of a full \(D\)-cocycle when forming discrepancies at arbitrary positive integers. Its conclusion is a transfer into the full solenoid valid for \(D_S\). Thus one can correct the full law before projecting again. The residual translation at any fixed \(q\in D\) is homogeneous under \(D_S\), by commutation, hence is of the form \(\iota_\infty(e^{2u}c_q)\). Membership in \(G\), the real image plus torsion in the smaller compact group, is preserved in both directions under the resulting affine maps at integers. For the inverse implication subtract the divided real part and multiply by the order of the remaining torsion element. The normalized real law on \(G\) is constant by density of \(\log D_S\), finite and nonzero by the first coefficient. Translation of this law by \(c_n/n^2\) forces \(c_n=0\). Inversion gives all rational times.

A failed test along any sequence of pairs with \(s^2\to a\) gives a limit probability kernel by weak compactness in duality with \(L^1(\mathbb R;C(L))\). The fixed first coefficient excludes Haar on a positive-measure set. The translations of each \(Z_q\) converge locally in measure, sufficient after testing against \(L^1\) by approximation on bounded intervals. Commutation leaves the additive defect \(R_a Z+R_{2-a}Z-2Z\). It belongs to the coboundary image by the preceding full-action argument. The defect set is Borel by continuous injection of \(\mathcal U/E\), and is common to all tests and sequences. On a positive set the local four-pair argument works with proportion \(2x/(x+y)\). Taking differences eliminates the midpoint term. The rational square dilation gives \(A(1)=\xi\) and moves the resulting formula to every positive argument.

## Measurable cohomology

[Theorem A of Austin and Moore](https://arxiv.org/pdf/1004.4937#page=7) applies with locally compact second countable group \(\mathbb R\) and trivial Fréchet module \(\mathbb R\). Thus the vanishing needed in degrees two and three follows from the continuous calculation. Its signs check out. Integrating the last argument in \(dC\) gives \(C-(-1)^ndB\), and differentiation of \(dF\) in the last variable at zero gives \(\partial_n dB_1=(-1)^{n+1}\partial_n F\). Both primitives vanish at the last argument zero.

For a measurable cocycle \(c\) in the solenoid the order \(c(x,t)\) in \(U_t\) is important. The cocycle identity gives \(U_t U_r=D_{c(t,r)} U_{t+r}\) without assuming symmetry. The pullback of the compact-kernel quotient is locally compact by the convergent subsequence argument in the draft. Its continuous central commutator becomes an alternating bicharacter on \(\mathbb R^2\) at every frequency, necessarily zero.
The extension is therefore abelian, and the factorial lifts on the dual fit together by divisibility of \(\widehat{\mathbb R}\). Pointwise splittings can be chosen measurably by the Borel inverse on the quotient by the closed kernel of \(d\), followed by a Borel section. The \(E\) obstruction in degree three is a real cocycle, since \(E\) is the closed kernel of a continuous map, identified with \(\mathbb R\) by continuous injection and Borel inversion. The same argument in degree two permits lifting a continuous homomorphism.

The additive lift \(J_0\) has real coefficient functions by joint representatives, Fubini and pointwise correction of the homomorphism law. A continuous homomorphism \(\mathbb R\to L\) is determined by its first frequency since rational multiplication commutes with the homomorphism by unique divisibility. In the identity involving \(R_aJ_0-J_0(a\cdot)\), the common factor \(t e^{2u}a q^2\) cancels. The resulting \(b_\alpha\) can be chosen jointly measurable modulo constants, with defects real \(2\)-cocycles. Subtracting a splitting cochain and using one typical base point \(u_0\) gives \(B(u)=b_{u-u_0}(u_0)\). Its difference in \(u+\log q\) removes exactly the residual nonconstant part of each \(c_q\).

## The two applications

In the suspension, translating the label by one multiplies the real homomorphism by \(e^{-2}\). The Laurent module is free on at most \(d\) generators. The uniqueness calculation for the real homomorphism uses the earlier scalar rigidity theorem and then the restricted homogeneous kernel to extend from \(D_S\) to \(D\). A transfer for \(c\log q\) is \(\iota_\infty(cue^{2u})\), so the normalization at \(2\) in the flow section is consistent.

For the counting bundle the flow uses \(R_q^{-1}\) because pullback of one output frequency sends it to \(R_q\) acting on the input labels. The forward graph argument prevents loss of mass at a fixed initial label. Measurable representatives can be obtained by countably valued approximations with summable errors, and only fixed-time or fixed-pair identities are required prior to Fubini. The affine rule
\[
 \beta(qr,b)=q^2 R_q(T_r b)^*\beta(r,b)+\beta(q,T_r b)
\]
gives the claimed normalized cocycle after evaluation at \(R_{qr}(b)^{-1}v\).

A measurable finite-dimensional span is constant by ergodicity, using the countable family of determinants. For the law of its coordinate functionals the inductive decomposition is justified by pairwise intersections of remaining positive-mass subspaces having zero remaining mass. A single chosen functional in each subspace outside the logarithmic one is enough. Normalizing restrictions and passing to a common subsequence then gives divergence off a proper null subspace in each component. The defect sets used on the other labels are jointly Borel, so the orbit integration has a common almost-everywhere slope set. The shrinking intervals for the two arguments are compatible by the sequential criterion and the availability of escape on every open interval. The surviving Fourier law has signs \((v,v,-2v)\), giving exactly the displayed sampling by \(x+y,x-y+z,x\), including the conditional kernel over \(b\). Translation continuity on each positive fibre gives positive probability. Finally the zero extension of \(D_b\) attains its exterior-square norm on the span of \(W_b\), where the equivariance is valid. Tightness of the first factor \(\|\bigwedge^2D_{T_q b}\|\) suffices for the contradiction in probability, without any integrability assumption.

## Sources at 07:10 UTC

```text
ae5d07d739b49d23529e187b9a38e860c60fab19418b4d30f3a1a5ee12380bfa  exploration/simplification-dec30/squares-height-bridge.tex
5f905daeeaeddd8256d2dd1a7df8418aca2ea454928cf0225d47c687b7629a0b  exploration/simplification-dec30/squares-height-bridge-application.tex
9bbc727760697b9cf94d3a16189e300a0adfaa59fa4c5e768086578bd6f87dac  exploration/simplification-dec30/squares-height-flow.tex
```
