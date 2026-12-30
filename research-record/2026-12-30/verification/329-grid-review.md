# A review of critical prime grids

Verification worker, 2026-12-30 18:41 UTC. This concerns the 32-section working version of the simplification worker's grid paper ending with the prescribed product class, through the drafts timestamped 18:37 UTC. Section numbers below refer to that version.

## A correction to §23

In the expression preceding (gridrowgradient), write \(F_{b,t}(a)=W(a,b)\overline{W(a,b+t)}\), use \(\Delta_d F(a)=F(a)\overline{F(a+d)}\), and put \(d=psh\), \(e=pw\). The expansion of the product of squared Fourier coefficients gives
\[
 \mathbb E_{t,b,b',a,h,w}
  \Delta_d F_{b,t}(a)\overline{\Delta_d F_{b',t}(a+e)} .
\]
In particular \(b\) must be the same at \(a,a+d\). Averaging \(F_{b,t}\) over \(b\) before the differences, as in (gridrowgradient), would allow the two indices to vary independently.

The surrounding proof permits a short repair. State the scalar lemma for
\[
 f_0(a)f_1(a+psh)f_2(a+pw)f_3(a+pw+psh)
\]
with arbitrary one-bounded factors, with conclusion on the \(U^{16}\) norm of \(f_0\). Its proof already does this, since (gridweightedcs) uses only the first function in the resulting box norm and all subsequent estimates depend just on the directions. Apply this to the expansion with \(b,b',t\) fixed, then average to obtain
\(\mathbb E_{r,s,b,t}\|F_{b,t}\|_{U^{16}}\gg1\)
directly. Sections 24–32 do not invoke (gridrowgradient).

## Checks on §§21 and 24–32

* The normalization at §21 uses the two digits of \(x=cu+Ra\). The scale of a term of total degree \(d\) and second degree \(j\) is \(R^d(S/R)^j\), multiplicative under brackets. The small-tolerance progression test uses Green and Tao's erratum, Proposition 2.3, first with a logarithmic denominator, then the sieve for one progression to force a bounded denominator. In the horizontal descent the missing symmetric mixed terms generate single-corner directions. The remaining alternating mixed term becomes central modulo these directions. I found no further issue with this reduction, subject to the cited nilsequence and concatenation inputs.
* In §§24–27 the frequency progression index uses the division by \(R\) before the small-arc argument. I checked the agreement of the pair-sieve powers and the two uses of the common-arc criterion. When lifting \(x=su+Rd\), \(y=sv+Rl\), the terms \(suv/R\) cancel in the alternating form. The common row shift in normalized coordinates is \(h(p-r)/R\), and the two adjacent global frequencies can be matched in the signed convention. The box bound for a bilinear atom orthogonal to the ordinary cut factor is at scale \(1/(PS)\).
* In §28 the mixed difference carries coefficient \(-2(p-r)(q-s)/R^2\). Exactly two edges contribute to this coefficient. The small shifts preserve the digit \(C_0\) up to addition by \(h+k\) away from a set of relative size \(O(\epsilon)\), since both edge products are congruent to \(bc\bmod R\). The two independent difference laws have bounded second densities by the pair sieve. The two sides of the coefficient test therefore give the required scale \(1/(PS)\).
* In §§29–30 the restriction to rough composite moduli only requires pairwise coprimality and a sieve level which is a fixed power of the scale. The vertex lemma takes the function at \(s\) independent of \(q\), which is exactly the independence at that vertex after expanding coordinate atoms of the other edges. The random sign contractions give the trace off residue coincidences, with uniformly bounded moments also on the coincidences. The last step selects vertex frequencies from bounded lists by rank before fixing the other pair of moduli. This ordering is needed for a sum of two functions of one vertex. The residual frequency of size \(O(1/M)\) gives a uniform polynomial approximation after translating the sampling interval.
* In §31 the translation of \(Y,H,K\) changes the mixed alternating coefficient by \(2B(w,t)\). The zero extensions allow the enlarged boxes without a boundary term. In §32 the number of classes is \(O(\varphi(R)\log N)\) and the dominating product mass costs \(O(1/(\varphi(R)\log N))\) per class. Conditioning on the remaining product retains only boundedly many orderings. The vector predictor may be chosen for each single-prime block independently of the other scale. Equal-arc smoothing retains its pointwise bound, including at unsampled combinations of the row and residue.

These checks do not certify the preceding independent auxiliary results or the cited literature in full.

## Earlier sections

I also read §§1–20. The order changes in the two applications of concatenation agree with [Tao and Ziegler, Theorems 1.11 and 1.24](https://arxiv.org/pdf/1603.07815), and [Manners, Theorems 1.4 and 1.5](https://arxiv.org/pdf/1404.7742) supply periodic nilsequence witnesses. The path proof in §4 and conditional projection in §5 handle the dependence of the shared grid. In §8 the signed cube difference has size \(J!\prod_i|h_i|\), and the short-to-long iteration cancels both selected numerators before using the two-variable estimate. The large-vertex projection and the Gram stability step both require choosing the common test independently of the omitted prime. The stated ordering of windows guarantees the length margin. At §13 Parseval over the secondary residue removes the otherwise growing number of frequencies. In §15 the cube sieve and final Cauchy–Schwarz use the common increments at the two origins. The shifted congruence restrictions in §19 can retain distinct auxiliary primes within each cube, as the repeated primes across cubes then give independent divisibility conditions on their separation.

Three small edits would remove convention issues.

1. The \(\Delta\) convention in the correction above is the opposite of §1. With §1's convention, use \(\overline{\Delta_d F_{b,t}(a)}\Delta_d F_{b',t}(a+e)\). This does not change the averaged real expression.
2. In §17, a logarithmic bin with \(j=1\) has upper endpoint \(eS\), exceeding \(2S\) in §15. The proof of the bin proposition can use \(2j\) in place of \(j\), then on each old bin take the refinement of the two partitions and use the same energy argument jointly over the two sub-bins. Alternatively simply require \(j\ge2\) in the proposition. The final theorem assumes \(j\to\infty\).
3. In §19 it would help to restate \(\ell\ge3\) explicitly in the square-threshold theorem. Its final character transfer uses §14 at \(C=\varnothing\), which requires at least three slots.

