# Three squares in arithmetic progression, logarithmic averages

This note proves a restricted spectral result for the multiplicative-density question. It leaves the case of arbitrary multiplicative actions open. The proof uses a change of averaging measure, a one-point estimate over quadratic integer rings, and a positive-definite inequality for the drift phases.

## Result

Write
\[
 A=m^2+2mn-n^2,\quad B=m^2-2mn-n^2,\quad C=m^2+n^2.
\]
Then \(A^2+B^2=2C^2\), with \(0<B<C<A\) when \(0<n<m/4\). The two real forms are norms of \((m\pm n)+n\sqrt 2\) in \(\mathbb Z[\sqrt 2]\), and \(C\) is the norm of \(m+in\). Their sets of odd split primes are
\[
 S_A=S_B=\{p\equiv 1,7\pmod 8\},\qquad S_C=\{p\equiv 1,5\pmod 8\}.
\]
For a completely multiplicative phase \(\xi\), let \(\xi\in\mathscr P_Q\) if for some Dirichlet character \(\chi\) modulo \(d\) and \(t\in\mathbb R\),
\[
 \sum_{p\in S_Q,\ p\nmid d}\frac{|\xi(p)-\chi(p)p^{it}|^2}{p}<\infty.
 \tag{1}
\]
In particular \(\mathscr P_A=\mathscr P_B\).

**Restricted recurrence theorem.** Suppose the positive rationals act by probability-preserving maps and \(E\) is measurable of measure \(a>0\). Suppose the spectral measure \(\sigma\) of \(1_E\) is carried by \(\mathscr P_A\). Then
\[
 \sup_{0<n<m/4}\int T_A1_E\,T_B1_E\,T_C1_E\,d\mu\ \ge a^2.
 \tag{2}
\]
No hypothesis is imposed on the behavior of phases at primes \(3,5\bmod 8\). For example, all split real primes can act trivially, while each prime \(5\bmod 8\) acts by its own independent Bernoulli shift. The theorem includes tests with continuous spectrum in those primes. The usual multiplicative correspondence principle gives the corresponding restricted result for a positive-density set whenever the coordinate test in a correspondence system satisfies the hypothesis. This extra hypothesis does not follow from positive density.

The choice of \(S_A\) is significant. The two endpoints \(A,B\) have the same local laws, so (1) makes the translates at the endpoints nearly agree. A one-point cancellation theorem can then handle the middle term.

## Precedents and scope

* [Frantzikinakis–Klurman–Moreira, 2407.08360](https://arxiv.org/pdf/2407.08360), Definitions 2.2–2.3, Conjecture 2, Theorem 3.1 and §4. Their definition of pretentiousness relative to a form agrees with (1) here. The vanishing of correlations on two distinct irreducible forms under relative aperiodicity of one is conjectural there, even for some products of Liouville values under logarithmic averaging. Theorem 3.1 concerns linear forms with at most one irreducible quadratic. The elementary concentration argument below is a special case of the method in their §4, also used in this repository in `sections/mixed.tex`.
* [Frantzikinakis–Mountakis, 2508.09778](https://arxiv.org/pdf/2508.09778), Theorem 1.1 and §5, proves recurrence in pretentious systems, including this equation. Here (2) allows arbitrary action on the additional primes above, by proving a cancellation estimate for the middle term. The positive-definite averaging below handles continuous spectral measures.
* The [2026 preprint on ordinary two-point correlations](https://github.com/openai/math/blob/main/preprints/Ordinary-two-point-correlations-of-multiplicative-functions-September-24-2026/build/introduction.tex) concerns affine arguments in one variable. None of the three forms here splits over the rationals. The projection onto ordinary affine correlations is not immediate.
* [Bloom's account of the additive-density problem](https://thomasbloom.org/notes/squares3ap.html) concerns natural density. In a multiplicative Følner sequence, the proportion of multiples of any fixed positive integer tends to one, by comparison with its dilation. Thus avoiding patterns by fixed divisibility restrictions can behave differently.

## Logarithmic averages and a one-point lemma

For an integer \(Y\ge 2\), \(0<\delta<1/4\), and \(X>1\), let \(\langle\cdot\rangle_{Y,\delta;X}\) denote the probability average with weights \(1/C\) over
\[
 0<n<\delta m,\quad C\le X,\quad (m,n)\equiv (1,0)\pmod{Y!}.
 \tag{3}
\]
For fixed \(Y,\delta\) the normalizing denominator is asymptotic to \((\arctan\delta)\log X/(2(Y!)^2)\), by angular lattice counting and partial summation. The following scalar assertion suffices for (2) with \(Q=C\).

**Logarithmic one-point lemma.** Let \(Q\) be any of \(A,B,C\), and \(f\) a completely multiplicative phase. Suppose that no Dirichlet character \(\chi\) satisfies (1) for \(f\) on \(S_Q\) with \(t=0\). Then
\[
 \lim_{X\to\infty}\langle f(Q)\,W(m,n)\,w(n/m)\rangle_{Y,\delta;X}=0
 \tag{4}
\]
for every fixed \(Y,\delta\), bounded periodic \(W\) on \(\mathbb Z^2\), and Riemann-integrable \(w\) on \([0,\delta]\).

The restriction to split primes is necessary. For example, the completely multiplicative phase equal to \(-1\) at primes \(3\bmod 8\) and \(+1\) at all other primes is one on every Gaussian norm, since these inert primes have even valuation there. It is globally aperiodic. For a putative character of modulus \(d\), a twist with \(t\ne 0\) is impossible already on \(p\equiv1\bmod \operatorname{lcm}(8,d)\). In fact on this class \(\sum p^{-s}\) diverges and \(\Re\sum p^{-s+it}\) is bounded above as \(s\downarrow1\), by averaging \(\log|L(s-it,\chi)|\) over the characters of this modulus. At \(t=0\) one would need a character on all unit classes modulo \(\operatorname{lcm}(8,d)\) equal to the prescribed sign on their reductions modulo 8, which is impossible since \(5\cdot7\equiv3\bmod 8\).

### Reduction to ideal averages

Let \(K=\mathbb Q(i)\) or \(\mathbb Q(\sqrt 2)\), \(O\) its ring of integers and \(z\) the element above corresponding to \((m,n)\). These changes of integral basis have determinant one. Both rings are norm Euclidean by rounding the two coefficients to the nearest integers, hence have class number one. Write \(N\mathfrak a\) for the positive norm of an integral ideal and \(N z\) for the signed field norm.

On the closed angular interval in (3), \(Q/C\) is bounded above and below by positive constants. Replace the weight by \(1/Q\) absorbing \(Q/C\) into the angular factor, and the upper cutoff by \(Q\le X\). The cutoff change costs \(O(1)\) before dividing by \(\log X\). Include the grid in \(W\), with a common period \(M\).

One may first restrict to elements prime to \(M\). For the general case fix the ideal factor \(\mathfrak b\) supported on primes over \(M\), choose a generator \(b\), and write \(z=bz'\) with \(z'\) prime to \(M\). This multiplies the weight by \(1/N\mathfrak b\), the tested phase by \(f(N\mathfrak b)\), rotates or translates the angular coordinates and changes the periodic function to another modulo \(M\). The cases with a valuation at any one of these finitely many prime ideals larger than \(L\) have upper limiting logarithmic mass \(O_M(2^{-L})\) by lattice density in the fixed sector. Thus it suffices to treat the coprime case with arbitrary compact angular support away from zero divisors at infinity.

Put
\[
 V=K_\infty^\times/\mathbb R_{>0},\qquad
 H_M=(V\times(O/MO)^\times)/O^\times.
\]
The units act diagonally. In the Gaussian case \(V\) is a circle and the units form a finite group. In the real case \(V\cong\{\pm1\}^2\times\mathbb R\), with real coordinate \(r=\frac12\log|\sigma_1(z)/\sigma_2(z)|\). The unit group is generated by \(-1,1+\sqrt2\). Thus \(H_M\) is compact. A coprime ideal \((z)\) determines a point \(h((z))\) of this group. Summing the angular-residue weight over all generators of each such ideal gives a bounded Riemann-integrable function on \(H_M\). Indeed the support of the original weight is compact in \(V\), and the sum has boundedly many terms per orbit.

For clarity, the points \(h(\mathfrak a)\) for coprime ideals of norm at most \(X\) equidistribute with Haar law, and their number is \(c_M X+O_M(\sqrt X+1)\) with \(c_M>0\). In the Gaussian case count all generators and divide by four. In the real case use representatives with \(\sigma_1>0\), \(0\le r<\log(1+\sqrt2)\), and both possible signs of \(\sigma_2\). With \(u=|N z|\) the area measure in either angular description is a constant times \(du\) times Haar measure in the angular coordinate. The regions cut out by any fixed angular subinterval and \(u\le X\) are dilates by \(\sqrt X\) of bounded sectors with rectifiable boundary. Counting lattice points in each residue class gives the stated error for intervals. This also gives an \(O_{M,\eta}(\sqrt X+1)\) error for each fixed smooth character \(\eta\), by integration by parts in the angular variable. Partial summation gives equidistribution for the logarithmic weights as well.

By continuous approximation and character approximation on \(H_M\), it now suffices to consider
\[
 D_X=\frac1{c_M\log X}\!
 \sum_{\substack{N\mathfrak a\le X\\(\mathfrak a,M)=1}}
 \frac{f(N\mathfrak a)\eta(h(\mathfrak a))}{N\mathfrak a}
 \tag{5}
\]
for a continuous character \(\eta\). We abbreviate \(\eta(h(\mathfrak a))\) by \(\eta(\mathfrak a)\).

### A Bessel inequality

Suppose \(D_X\to D\ne0\) along a subsequence. For each fixed prime ideal \(\mathfrak p\nmid M\), putting \(q=N\mathfrak p\), the same average with \(1_{\mathfrak p\mid\mathfrak a}\) inserted tends to \(D f(q)\eta(\mathfrak p)/q\). This follows by removing the prime factor and using \(D_{X/q}-D_X=o(1)\). The normalized untested averages of the divisibility indicators tend to \(1/q\), and those of products at distinct primes tend to the products of the means. Thus the centered indicators are asymptotically orthogonal with squared norms \((1-1/q)/q\). Applying Bessel to any finite family and passing to the limit yields
\[
 |D|^2\sum_{\mathfrak p\nmid M}
 \frac{|1-f(q)\eta(\mathfrak p)|^2}{q-1}\le 1.
 \tag{6}
\]
Equivalently one can first expand the squared distance from the projection onto a fixed finite family.

Write \(\psi(\mathfrak a)=\eta(\mathfrak a)\overline{\eta(\overline{\mathfrak a})}\). Comparing conjugate primes in (6) gives \(\sum_{\mathfrak p\nmid M}(1-\Re\psi(\mathfrak p))/N\mathfrak p<\infty\). If \(\psi\) were a nontrivial character on \(H_M\), the angular lattice estimate above would give \(\sum_{N\mathfrak a\le X,(\mathfrak a,M)=1}\psi(\mathfrak a)=O_{M,\eta}(\sqrt X+1)\). Thus its ideal Dirichlet series would remain bounded as real \(s\downarrow1\). But the logarithm of the absolute Euler product differs from that of the unweighted coprime ideal series by a bounded amount, by the summable discrepancy and the absolutely convergent higher powers. The unweighted series has a pole by the same lattice count. This contradiction proves \(\eta=\eta^\sigma\) under conjugation.

### Descent to a rational character

Pull \(\eta\) back to \(V\times(O/MO)^\times\) and write it as \(\eta_\infty\eta_f\). Conjugation reverses the continuous angular direction, so invariance makes \(\eta_\infty\) trivial in the Gaussian case and at most the sign of the norm in the real case. Also \(\eta_f\) is conjugation invariant. We verify that \(\eta_f\), pulled to the profinite units of \(O\), factors through the rational norm.

Indeed every local element of norm one at an odd prime is a quotient \(v/\bar v\) of units. For \(u\bar u=1\), take \(v=1+u\) if this is a unit and otherwise \(v=\omega(u-1)\) with \(\omega=i\) or \(\sqrt2\). In the split case failure of \(1+u\) to be a unit means both components reduce to \(-1\). At 2 the same quotient formula with \(v=1+u\) works in the field unless \(u=-1\), when one can take \(v=\omega\). Factoring off the uniformizer from \(v\) leaves only powers of \(i=(1+i)/(1-i)\) in the Gaussian case, or \(-1=\sqrt2/(-\sqrt2)\) in the real case. Each is a global norm-one unit. The global finite character is trivial there because the infinite character is trivial on norm-one units and \(\eta\) descends modulo units. Its odd local components are already trivial there. Hence the 2-adic component is trivial there too.

Consequently the continuous finite character descends to the compact image of the norm on profinite units. This character factors through the image modulo some rational integer \(d\), by compactness and its open kernel. It extends from that finite subgroup to \((\mathbb Z/d\mathbb Z)^\times\) by finite abelian character extension. Call the resulting Dirichlet character \(\lambda\). For any split prime \(p\nmid Md\) choose a generator of \(\mathfrak p\mid p\) of norm \(+p\) (use the norm \(-1\) unit in the real case). Its residues at primes dividing \(Md\) extend to a profinite unit by assigning one at all other primes. It follows that \(\eta(\mathfrak p)=\lambda(p)\). Equation (6) now contradicts the hypothesis in (4), with \(\chi=\bar\lambda\). This proves (4).

## Concentration for split-prime pretentiousness

Take \(\xi\in\mathscr P_Q\) with witnesses \((\chi,t)\) of modulus \(d\). At split primes outside the modulus put
\[
 \theta_Q(p)=\arg(\xi(p)\overline{\chi(p)}p^{-it})\in(-\pi,\pi],\qquad
 d_Q(R)=\sum_{p\le R}\frac{2\theta_Q(p)}p,
\]
where \(\theta_Q\) is zero at all remaining primes. In particular \(\sum_p |\theta_Q(p)|^2/p<\infty\). For \(L\ge\max(Y,d)\) let
\[
 s_L(Q)=\prod_{p\le L}p^{v_p(Q)},\qquad
 U_{Q,L}=\xi(s_L(Q))s_L(Q)^{-it}\chi(Q/s_L(Q)).
\]
For each fixed \(L\), \(U_{Q,L}\) is approximable in limiting mean square in (3) by bounded periodic functions. Indeed valuations at this finite set of primes have tails tending to zero by lattice equidistribution and the zero Haar measure of the zero set of a nonzero polynomial over \(\mathbb Z_p\). Once these valuations are bounded all factors are determined by residues of \((m,n)\). On taking \(L=Y\ge d\), the factor equals one identically since \(Q\equiv1\bmod Y!\).

The concentration estimate is
\[
 \limsup_{X\to\infty}
 \left\langle\left|\xi(Q)Q^{-it}
  -U_{Q,L}\exp(i(d_Q(X)-d_Q(L)))\right|^2\right\rangle_{Y,\delta;X}
 \ll \sum_{p>L}\frac{|\theta_Q(p)|^2}p+\frac1L.
 \tag{7}
\]
The constant after the limit is absolute, even for arbitrarily narrow fixed sectors or large fixed moduli as in (3).

To see this first use uniform counting in a shell \(N^2<C\le4N^2\) with the same grid and sector. For a modulus \(l\) prime to \(Y!\) and \(l\le N\), the total variation error from the uniform distribution modulo \(l\) is \(O_{Y,\delta}(l/N)\) by counting the lattice points in the fixed dilated region. For odd split primes \(L<p\le N^{1/10}\), \(Q\equiv0\bmod p\) is a union of two lines, with proportion \(2/p+O(p^{-2})\). The probability modulo \(p^2\) that \(p^2\mid Q\) is \(O(p^{-2})\), by lifting the nonzero solutions and counting the origin separately. At inert primes divisibility by \(p\) forces both variables divisible by \(p\). The total probability of an inert divisor or repeated prime in this range is \(O(1/L)+o_{Y,\delta}(1)\). For the remaining small split divisors, apply the Chinese remainder theorem to the variance of
\[
 \sum_{L<p\le N^{1/10}}\theta_Q(p)
   (1_{p\mid Q}-2/p).
\]
Its second moment is \(O(\sum_{p>L}|\theta_Q(p)|^2/p+1/L)+o_{Y,\delta}(1)\), since the total residue error is \(O_{Y,\delta}(N^{4/10-1})\). All constants in the two main terms are independent of the grid and sector because their limiting local proportions are uniform.

For \(p>N^{1/10}\) inert, summing the trivial count of multiples in both variables gives probability \(o_{Y,\delta}(1)\). At most a bounded number of larger prime factors occur, counting multiplicity. For each split prime above the cutoff, divisibility is a union of two lattice conditions, each with shortest nonzero vector \(\gg\sqrt p\). Indeed \(Q\) is irreducible and \(|Q(v)|\ll\|v\|^2\), so every nonzero vector in such a lattice satisfies \(p\le|Q(v)|\). Packing gives probability \(O_{Y,\delta}(1/p)\) since \(p\ll N^2\). Thus the larger split primes cost \(O_{Y,\delta}(\sum_{p>N^{1/10}}|\theta_Q(p)|^2/p)=o_{Y,\delta}(1)\) in mean square by Cauchy–Schwarz. The shell estimate with drift \(d_Q(N^{1/10})\) follows. The weight \(1/C\) costs only a factor four within a shell.

Finally on shells with \(N\ge X^\epsilon\), any fixed \(0<\epsilon<1/2\), the difference \(d_Q(X)-d_Q(N^{1/10})\) is \(o_\epsilon(1)\) uniformly, by Cauchy–Schwarz, the convergent square sum and \(\sum_{X^{\epsilon/10}<p\le X}1/p=O_\epsilon(1)\). Partition from the top cutoff downwards into complete dyadic shells. The rest has limiting logarithmic mass at most \(2\epsilon\). Let \(\epsilon\downarrow0\) to obtain (7).

**One unstructured slot.** Given three completely multiplicative phases \(\xi_A,\xi_B,\xi_C\) or any subcollection, the logarithmic average of their product along the corresponding forms is zero for fixed \(Y,\delta\) if one phase is outside its \(\mathscr P_Q\) and all others belong to theirs. More precisely, write \(Q_0\) for the distinguished slot and choose witnesses \(t_Q\) for all other slots. It suffices that the phase
\[
 f(n)=\xi_{Q_0}(n)\,n^{i\sum_{Q\ne Q_0}t_Q}
\]
have no witness with exponent zero on \(S_{Q_0}\). Indeed apply (7) to the other slots for arbitrarily large fixed \(L\), then replace their \(U_{Q,L}\) by periodic approximations. Their drift terms are scalars of modulus one, and their remaining archimedean factors, apart from the displayed radial power at \(Q_0\), give the continuous angular weight \(\prod_{Q\ne Q_0}(Q/Q_0)^{it_Q}\). Apply (4) and let the approximation errors tend to zero. The same reasoning allows any fixed bounded periodic and Riemann-integrable angular weights.

When all slots have witnesses whose exponents sum to zero, the corresponding explicit asymptotic for fixed \(Y,\delta\), with \(X\to\infty\) before \(L\to\infty\), is
\[
 \left\langle\prod_Q\xi_Q(Q)\right\rangle_{Y,\delta;X}
 =
 \exp\left(i\sum_Q(d_Q(X)-d_Q(L))\right)
 \left\langle\prod_Q U_{Q,L}(Q/C)^{it_Q}\right\rangle_{Y,\delta;X}
 +\operatorname{err}_{L,X},
 \qquad \lim_{L\to\infty}\limsup_{X\to\infty}|\operatorname{err}_{L,X}|=0.
 \tag{8}
\]
Here \(U_{Q,L}\) multiplies \((Q/C)^{it_Q}\). The second average has a limit for fixed \(L\), given by the product of the finite-prime expectation on the grid and the uniform angular expectation. In particular the drift need not have a limit. If the exponents sum to a nonzero number the logarithmic average is zero by the same approximation and the vanishing of the logarithmic mean of a nontrivial radial power. This last assertion follows by partial summation from angular lattice counting.

## Proof of the restricted recurrence theorem

Write \(F=1_E\). Let \(\delta_Y=1/(10Y)\) and suppress \(\delta_Y\) from the averaging notation. On \(\mathscr P_A=\mathscr P_B\) use the same witnesses for both slots. Thus their drifts are identical. For fixed \(\xi\) there, by (7) with \(L=Y\), and since \(A/B\to1\) uniformly on these shrinking sectors,
\[
 \lim_{Y\to\infty}\limsup_{X\to\infty}
 \langle|\xi(A)-\xi(B)|^2\rangle_{Y;X}=0.
\]
By the spectral theorem, reverse Fatou and dominated convergence this also holds for \(\langle\|T_AF-T_BF\|_2^2\rangle_{Y;X}\). For indicators the difference between the pair integral \(\int T_AF\,T_CF\) and the triple integral is nonnegative and bounded by \(\int T_AF(1-T_BF)=\frac12\|T_AF-T_BF\|_2^2\).

Let \(\mathscr M\subset\mathscr P_A\) be the phases with witnesses on \(S_A\) and \(S_C\) having the same exponent \(t\), allowing different characters. This is Borel and witnesses may be chosen measurably. Indeed enumerate the two characters and an integer \(K\) bounding \(|t|\) and both sums in (1). Each such condition is compact as a subset of \(\widehat{\mathbb Q_{>0}}\times[-K,K]\), being given by closed partial sum conditions. Take the first available index and the least available \(t\), measurable by projecting compact sets with an additional closed upper bound on \(t\). At \(\xi=1\) use the trivial witnesses. Define
\[
 Z_R(\xi)=\exp(i(d_A(R)-d_C(R)))\quad(\xi\in\mathscr M).
\]
For \(\xi\in\mathscr P_A\setminus\mathscr M\), the one-unstructured-slot argument applied to \(\xi(A)\overline{\xi(C)}\) gives zero limit for each fixed grid and sector. In fact a zero-exponent witness for \(\overline{\xi(n)}n^{it_A}\) on \(S_C\) would give matching witnesses. For \(\xi\in\mathscr M\), equation (7) with \(L=Y\) gives mean error tending to zero in the successive limits in replacing \(\xi(A/C)\) by \(Z_X(\xi)\overline{Z_Y(\xi)}\), as \(A/C\to1\) uniformly. Integrating and using the preceding indicator estimate, we get
\[
 \lim_{Y\to\infty}\limsup_{X\to\infty}
 \left|\left\langle\int T_AF\,T_BF\,T_CF\,d\mu\right\rangle_{Y;X}
 -\Re\int_{\mathscr M} Z_X\overline{Z_Y}\,d\sigma\right|=0.
 \tag{9}
\]

Given \(\epsilon>0\) and \(k\ge 2\), choose increasing integers \(R_1,\ldots,R_k\) so that (9) has error below \(\epsilon\) at all \((Y,X)=(R_i,R_j)\) with \(i<j\). This is possible recursively by the order of limits. The average over \(i<j\) of the model integrals is
\[
 \frac1{k(k-1)}\int_{\mathscr M}\Big(\big|\sum_{j=1}^k Z_{R_j}\big|^2-k\Big)\,d\sigma
 \ \ge\ \sigma(\{1\})-\frac{\sigma(\mathscr M\setminus\{1\})}{k-1}
 \ \ge\ a^2-\frac{a}{k-1}.
\]
The atom at one has mass at least \(a^2\) by projection onto the invariant functions. Hence a nonconstant triple has intersection measure at least \(a^2-a/(k-1)-\epsilon\). This proves (2).

## What remains

For example, a single phase oscillating on the common split class \(1\bmod 8\) can be outside all three relative pretentious classes. Even with just the two endpoints, the estimate above does not settle the logarithmic average of \(\lambda(A)\lambda(B)\), where \(\lambda\) denotes the Liouville function. For the full density problem a spectral estimate for scalar pairs would not by itself give a characteristic factor for arbitrary threefold correlations. In the argument above the endpoint comparison supplies that additional step only under (1).

## Ordinary averaging and an invariant factor

For a form \(Q\) among \(A,B,C\), a phase outside \(\mathscr P_Q\) actually has zero ordinary average on each fixed angular sector and grid as in (3), including bounded fixed periodic and Riemann-integrable angular weights. The same is true if one also imposes a fixed subinterval of \(C/X\) of positive length in \([0,1]\). This stronger statement uses [Debruyne–Maes–Vindas, *Halász's theorem for Beurling generalized numbers*, Theorem 2.4](https://arxiv.org/pdf/1902.03870#page=4). Here are the details of the application.

Use the ideal reduction in the proof of (4). In ordinary averages, the radial cutoff for the ideal norm now depends on direction through \(Q/C\), and on a fixed removed ideal factor. Approximate it above and below by angular step functions. The region between the bounds has arbitrarily small limiting relative size by angular lattice counting. Thus one needs
\[
 \sum_{N\mathfrak a\le X,\ (\mathfrak a,M)=1}
 f(N\mathfrak a)\eta(\mathfrak a)=o(X).
 \tag{10}
\]
The Beurling primes are \(q=N\mathfrak p\), for prime ideals \(\mathfrak p\nmid M\), with multiplicity. The generalized integers count the ideals, so have positive density \(c_M\) by the lattice count above. The Chebyshev upper bound follows from the ordinary Chebyshev bound, since at most two prime ideals lie over each rational prime and their norms are \(p\) or \(p^2\). In the notation of the cited theorem, the prime-power measure and twisted measure are
\[
 d\Pi=\sum_{\mathfrak p\nmid M}\sum_{j\ge1}\frac{\delta_{q^j}}j,
 \qquad
 g\,d\Pi=\sum_{\mathfrak p\nmid M}\sum_{j\ge1}
   (f(q)\eta(\mathfrak p))^j\frac{\delta_{q^j}}j.
\]
Thus \(|g|\le1\), including at atoms with several contributions. The convolution exponential of the twisted measure counts the left side of (10), by the ideal Euler product. If (10) fails, Theorem 2.4, specifically the implication from failure of (2.10) to convergence of (2.8), gives some real \(t\) with
\[
 \sum_{\mathfrak p\nmid M}
 \frac{|1-f(q)\eta(\mathfrak p)q^{-it}|^2}{q}<\infty.
\]
The conjugate-prime comparison and descent after (6) give \(f\in\mathscr P_Q\), a contradiction. This proves (10). In particular the cancellation assertion with just one unstructured slot holds for ordinary averages as well. After concentrating the structured slots, absorb their common radial power into the remaining phase, which remains outside its relative pretentious class.

**Factor consequence.** The spectral subspace for \(\mathscr P_Q\) is the \(L^2\) space of an invariant factor \(\mathcal P_Q\). For \(\delta_Y=1/(10Y)\) let \(M_{Y,N}\) be the average of \(T_{Q(m,n)}\) with uniform lattice weights in the grid and sector (3) and with \(N^2<C\le(1+\delta_Y)N^2\) in place of the upper cutoff. Its spectral multiplier is \(m_{Y,N}(\xi)\). Then
\[
 \lim_{Y\to\infty}\limsup_{N\to\infty}
 \big||m_{Y,N}(\xi)|^2-1_{\mathscr P_Q}(\xi)\big|=0.
 \tag{11}
\]
Outside \(\mathscr P_Q\) this follows from (10) and the angular approximation. Inside, the shell proof of (7) applies on this narrower fixed shell with the same uniform constants after \(N\to\infty\). For fixed \(\xi\) and large \(Y\), all the small-prime factors equal one. Also \(Q/N^2\to1\) uniformly as \(Y\to\infty\). Thus \(\xi(Q)\) is close in mean square to one constant phase depending on \(Y,N\), proving (11).

Let \(P\) be the spectral projection. By (11) and bounded convergence, \(M_{Y,N}^*M_{Y,N}F\) approaches \(PF\) in \(L^2\) in these successive limits for each \(F\). Each approximant is a convex combination of Koopman maps. Thus \(P\) preserves positivity and constants, commutes with complex conjugation, and contracts \(L^\infty\). For bounded real \(F=PF\), Jensen gives \(F^2\le P(F^2)\), first on the approximants and then in the limit. Equality holds by preservation of the integral. Polarization makes the bounded range an algebra, and it is dense in the range by bounded approximation followed by projection. The bounded monotone class theorem gives the asserted factor.

## Adding the square-dilation factor

Suppose the ambient action is ergodic on a standard probability space. Let \(\mathcal S\) be the square-dilation factor in `sections/square.tex`. Its characters \(b\) come from equivariant maps to \(\widehat{\mathbb Q}\) and obey \(T_n b=b^{n^2}\) for integers \(n\ge1\). In particular for the forms here they obey
\[
 T_A b\cdot T_B b=(T_C b)^2.
\]
The following is another case of the desired recurrence.

**Extension.** Every positive-measure set in \(\mathcal P_A\vee\mathcal S\) has a nonconstant triple of positive intersection measure. The same conclusion applies to positive sets on a product of this system with an independent system mixing of order three along the three distinct ratios.

For completeness, each nonidentity square-dilation character \(b\) has Haar spectral measure on the multiplicative dual. Indeed the event that \(b\) is a root of unity is invariant under all integer dilations, and hence under their inverses. On this event the order of \(b\) has the same distribution as that of \(b^{n^2}\) and cannot increase, so it is unchanged almost surely for each \(n\). Taking all \(n\) forces order one. By ergodicity, a nonidentity \(b\) therefore has irrational angle almost surely. Weyl's theorem applied to \(b^{n^2}\), then invariance, gives \(\int b=0\). For distinct rational translates first clear their denominators using invariance, then apply this to the resulting nonzero power of \(b\). Thus the translates are orthonormal.

The subgroup \(\mathscr P_A\) has Haar measure zero. In fact, under Haar measure the values at different primes are independent uniform phases. Almost surely
\[
 \sum_{p\in S_A}\xi(p)\overline{\chi(p)}p^{-1-it}
\]
converges uniformly over compact \(t\)-intervals for every Dirichlet character. For each fixed interval and character, view the summands as independent centered vectors in the Sobolev Hilbert space \(H^1\) on the interval. Their expected squared norms are summable by \(\sum_p (1+\log^2 p)p^{-2}<\infty\), so use Hilbert-space martingale convergence and the one-dimensional Sobolev inequality. A countable intersection suffices. Divergence of \(\sum_{p\in S_A}1/p\) now excludes (1). Hence each nonidentity \(b\) has zero conditional expectation on \(\mathcal P_A\).

It follows that the two factors are independent. Their join is a product, with the second factor Haar on the compact dual \(G\) of the countable discrete character group \(\Gamma\) of square-dilation phases. In detail, the group is countable by orthogonality and separability. Its joint evaluation map has Haar law by the character criterion and generates \(\mathcal S\). Also \(\Gamma\) is torsion-free by the order argument above.

For any bounded test \(H\) on \(G\), the correlation
\[
 \int_G T_AH\,T_BH\,T_CH
\]
tends, as the slope \(n/m\) leaves each finite set, to
\[
 L(H)=\int_{G^2} H(u+w)H(u-w)H(u)\,du\,dw.
 \tag{12}
\]
Indeed for any fixed three characters \(b_1,b_2,b_3\), in additive notation the integral vanishes unless
\[
 A^2(b_1-b_2)+C^2(2b_2+b_3)=0.
\]
Since the group is torsion-free, either \(b_1=b_2\) and \(b_3=-2b_2\), or at most one value of \(A^2/C^2\) works. This latter value occurs at only finitely many slopes by nonconstancy. The first case is exactly the Fourier condition on the right of (12). Use trigonometric polynomial approximation with uniformly bounded approximants in \(L^1\), for instance by positive convolution approximations, to pass to bounded tests. If \(H\) is the indicator of a positive-measure set, then \(L(H)>0\), since the integral over \(u\) is continuous in \(w\) by translation continuity in \(L^1\), and is positive at zero.

Write \(F_b\) for the indicator of the fiber of the given set over a point \(b\) of the first factor. Choose a positive-measure indicator \(H\) in the support of the distribution of \(F_b\) in \(L^1(G)\). Such a choice exists by separability and positive total measure. Then the base set
\[
 D=\{b:\|F_b-H\|_1<L(H)/12\}
\]
has positive measure. For all but finitely many slopes, (12) is within \(L(H)/4\) of its limit. For these slopes, if the three translated base points all lie in \(D\), the fiber triple intersection is at least \(L(H)/2\), by replacing the three fibers one at a time and using Haar invariance. Apply (2) to \(D\) on the first factor. Its proof still works omitting the exceptional slopes, since each fixed slope contributes bounded weight before normalization by \(\log X\) in (3). This proves the extension. An extra independent three-mixing factor is handled by the same fiber argument over the join, since three-mixing gives a positive limit for each fixed positive test on the extra factor.

## A different averaging family with prime factors only 1 modulo 8

An explicit change of variables reduces the simultaneous prime support of **all three** entries. Set
\[
 u=s^2-10t^2,\qquad v=4st,\qquad
 m=u^2+6v^2,\qquad n=2uv.
 \tag{13}
\]
Use the same \(A,B,C\) as above, now degree-eight forms \(A_*,B_*,C_*\) in \((s,t)\). If \(s,t\) are coprime and \(s\equiv1,\ t\equiv0\bmod 7!\), every prime divisor of \(A_*B_*C_*\) is \(1\bmod 8\). The entries satisfy the desired identity identically. For \(0<t/s<1/100\) they are positive, distinct, and \(0<n<m/4\).

Indeed the grid removes primes at most 7. For \(p>7\), the pair \((u,v)\) cannot vanish together modulo \(p\). If \(v\equiv0\), each form is \(u^4\bmod p\), so take \(v\ne0\). Also \(m,n\) cannot vanish together. If \(p\mid A_*B_*\), then \(n\ne0\) and \(2\) has a square root \(r\) mod \(p\) by the real norm factorization. One of
\[
 m\pm (1+r)n
  =(u\pm(1+r)v)^2+((1-r)v)^2
\]
is zero for a suitable choice of sign and of \(r\). The second summand is nonzero. Hence \(-1\) is a square as well, forcing \(p\equiv1\bmod8\).

If \(p\mid C_*\), then \(-1\) is a square, with square root \(i\), since \(m,n\) do not both vanish. Write \(\beta=u/v\) in \(\mathbb F_p\). Since
\[
 C_*=u^4+16u^2v^2+36v^4,
\]
the equation is \(\beta^2+6=\pm 2i\beta\). Completing the square gives \(\beta=i(\epsilon+r)\) with \(\epsilon=\pm1\) and \(r^2=7\). On the other hand \(v=4st\ne0\), so \(s/t\) is a root of \(X^2-4\beta X-10\) and \(\beta^2+5/2\) is a square. But
\[
 \beta^2+5/2=-2(1+\epsilon r/2)^2.
\]
The last parenthesis is nonzero for \(p>7\). Thus \(2\) is a square and again \(p\equiv1\bmod8\). This argument also applies projectively modulo every \(p>7\). For arbitrary pairs on the grid, canceling a common factor of \(s,t\) therefore gives the same prime support, since the reduced pair still has first coordinate a unit and second zero at the small primes.

**A complementary recurrence theorem.** Suppose \(\sigma_{1_E}\)-almost every phase \(\xi\) has a Dirichlet character \(\chi\) modulo \(d\) and exponent \(\tau\) for which
\[
 \sum_{p\equiv1\ (8),\ p\nmid d}
 \frac{|\xi(p)-\chi(p)p^{i\tau}|^2}{p}<\infty,
 \qquad
 \xi(p)-\chi(p)p^{i\tau}\longrightarrow0
 \quad (p\to\infty,\ p\equiv1\bmod8).
 \tag{14}
\]
Then (2) holds already using (13). This places no conditions at all on any other prime class. It includes actions trivial at primes \(1\bmod8\), and actions given there by Dirichlet and archimedean characters with finitely many exceptions.

To prove the quantitative assertion, let \(Q_*\) range over \(A_*,B_*,C_*\), and let \(\rho_Q(p)\) count the distinct projective zeros of \(Q_*\) modulo \(p\). Each \(Q_*(1,0)=1\), so \(\rho_Q(p)\le8\), and the calculation above gives \(\rho_Q(p)=0\) at \(p>7\) outside the single class. Also \(\rho_A=\rho_B\) since \(t\mapsto-t\) interchanges the endpoints. The degree-eight forms are squarefree over \(\mathbb Q\). In the coordinate \(u/v\), the four roots for either endpoint are \(\pm(1+r)\pm i(1-r)\) with the first sign fixed and \(r=\pm\sqrt2\). They are distinct and none is purely imaginary. The middle form has the four distinct roots \(i(\pm1\pm\sqrt7)\), none of square \(-5/2\). The map \(s/t\mapsto u/v\) has critical values with square \(-5/2\), so all these roots lift simply.

Choose \(Y\) large, \(M=Y!\), and use the uniform counting average over
\[
 N<s\le2N,\quad 0<t<s/(100Y),\quad
 s\equiv1,\quad t\equiv0\pmod M.
 \tag{15}
\]
Write \(\theta(p)=\arg(\xi(p)\overline{\chi(p)}p^{-i\tau})\) on the prime class in (14) away from \(d\), and zero elsewhere. Put \(d_Q(R)=\sum_{p\le R}\rho_Q(p)\theta(p)/p\). For each phase satisfying (14) one has, for all sufficiently large fixed \(Y\),
\[
 \limsup_{N\to\infty}
 \mathbb E_{(15)}
 \left|\xi(Q_*)Q_*^{-i\tau}-
  \exp(i(d_Q(N)-d_Q(Y)))\right|^2
 \ll \sum_{p>Y}|\theta(p)|^2/p+1/Y.
 \tag{16}
\]
Indeed the small primes up to \(Y\) are absent from \(Q_*\), and \(Q_*\equiv1\bmod d\). Common prime divisors of \(s,t\) cost \(O(1/Y)+o_Y(1)\) by lattice density for each fixed prime and the union bound \(O_Y(\sum_{p>L}1/p^2)\) for the tail as \(L\to\infty\). For \(Y<p\le N^{1/10}\) the local proportions for divisibility by \(p\) are \(\rho_Q(p)/p+O(1/p^2)\), and for \(p^2\) are \(O(1/p^2)\) once \(Y\) includes the finitely many discriminant primes, by simple-root lifting. The variance argument proving (7) applies with these proportions. For \(p>N^{1/10}\), outside the common-divisor exception, every prime is in the single class and the number of factors counted with multiplicity is bounded absolutely since \(Q_*\ll N^8\). Their contribution is thus \(o(1)\) by the second condition in (14). Finally \(d_Q(N)-d_Q(N^{1/10})=o(1)\) by Cauchy–Schwarz as before. This proves (16).

For clarity, witness selection in (14) needs no uncountable choice of parameters. First choose witnesses for the square sum alone by the compact projection procedure after (8). The exponent is unique. In fact differing exponents would make \(p^{i(\tau-\tau')}\) have finite squared distance from one on primes congruent to one modulo the common multiple of \(8,d,d'\), impossible by the Dirichlet series argument after (4). For equal exponents, the two characters must agree on every coprime class reducing to one modulo 8 by divergence of reciprocal primes on each class. Therefore the second condition in (14) is independent of this choice. The resulting spectral set is Borel.

Since \(d_A=d_B\), and \(A_*/B_*\) and \(A_*/C_*\) tend uniformly to one as \(Y\to\infty\), (16) gives the analogue of (9), now with \(X=N\) and all the spectral mass included. Use \(Z_R=\exp(i(d_A(R)-d_C(R)))\), with trivial witnesses at the identity. The same finite positive-definite inequality gives (2).

The second condition in (14) is a genuine extra restriction on this argument. The square sum alone allows arbitrary phases on a sparse sequence of primes with convergent reciprocal sum. The elementary large-prime packing bound used for quadratics does not give the required estimate for these degree-eight forms.

### An invariant factor and a weaker large-prime hypothesis

Write \(S=\{p\equiv1\bmod8\}\), and let \(\mathscr P_S\) require only the first condition in (14). Pick witnesses as above. For \(\xi\in\mathscr P_S\), let \(w_\xi(p)=\chi_\xi(p)p^{i\tau_\xi}\) when \(p\nmid d_\xi\), and assign any unit-modulus value at the finitely many remaining primes. A weaker sufficient condition for (2) than (14) is
\[
 \sigma_{1_E}(\mathscr P_S^c)=0,\qquad
 \lim_{\substack{p\to\infty\\p\in S}}
 \int |\xi(p)-w_\xi(p)|^2\,d\sigma_{1_E}(\xi)=0.
 \tag{17}
\]
Indeed the proof of (16) for the primes below \(N^{1/10}\) still applies pointwise on the spectral set \(\mathscr P_S\), giving a bounded error in phases tending to zero in the successive limits. For large primes integrate over the spectral measure first. On each pair with no common divisor of \(s,t\), the telescoping bound and Cauchy–Schwarz bound the integrated squared error by a fixed constant times the supremum of the integrals in (17) for primes above \(N^{1/10}\), since the number of such factors is bounded absolutely. One treats phases with \(d_\xi>Y\) by the trivial bound and lets \(Y\to\infty\). This gives the same integrated comparison as (9).

On a standard probability space, the vectors \(F\) satisfying (17) with \(\sigma_F\) in place of \(\sigma_{1_E}\) form the \(L^2\) space of an invariant factor \(\mathcal R_S\). We give the details in two steps.

**The square-sum factor.** First \(\mathscr P_S\) itself defines a factor \(\mathcal P_S\). Here is an elementary Beurling system for this purpose. Use four distinct labeled primes of size \(p\) for each \(p\in S\), and two of size \(p^2\) for each odd \(p\notin S\), with no even prime. Write \(a(n)\) for the number of generalized integers of size \(n\). Its Dirichlet series is the product of the four Dirichlet \(L\)-functions modulo 8, by comparing Euler factors. Hence \(a\) is the convolution of those four characters. Each supported integer is \(1\bmod8\).

For any fixed \(M\) divisible by 8 and any unit class \(r\bmod M\) reducing to \(1\bmod8\),
\[
 \sum_{n\le X,\ n\equiv r\ (M)}a(n)
   =c_M X+O_M(X^{3/4}(1+\log X)^2),\qquad c_M>0.
 \tag{18}
\]
To check this, expand the class by Dirichlet characters modulo \(M\). Exactly the four lifted characters modulo 8 multiply \(a(n)\) on the units by one. For any other twist all four characters in the convolution are nonprincipal, so the twisted sum is \(O_M(X^{3/4})\). A convolution of \(k\) nonprincipal periodic characters has partial sums \(O_M(X^{1-1/k})\) for \(k=1,2,3,4\). Split the tuples by inclusion-exclusion on the events \(n_j\le X^{1/k}\), which cover all tuples. If \(j<k\) variables are so restricted, sum the remaining \(k-j\) by induction, with absolute values on the restricted variables. The bound is
\[
 O_M\left(X^{1-1/(k-j)}
 \left(\sum_{d\le X^{1/k}}d^{-1+1/(k-j)}\right)^j\right)
 =O_M(X^{1-1/k}).
\]
The term with all variables restricted is bounded by periodicity. In the untwisted case convolve the three nonprincipal characters with the principal one. The threefold partial sums are \(O_M(X^{2/3})\). Split their input at \(X^{3/4}\) and the principal variable at \(X^{1/4}\) by the hyperbola identity. The principal sum contributes its density times \(X\) times the product of the three nonprincipal \(L(1,\chi)\) values, with primes dividing \(M\) removed. The error from summing the threefold convolution absolutely up to \(X^{3/4}\) is \(O_M(X^{3/4}(1+\log X)^2)\). The tail in the main term and the other two hyperbola terms are \(O_M(X^{3/4})\) by partial summation. This proves (18). The main constant is positive by nonvanishing at one and the real positive Euler products on the real line above one.

Set \(M=8Y!\) and average \(T_n\) with weights \(a(n)\) over \(X<n\le(1+1/Y)X\), \(n\equiv1\bmod M\). Outside \(\mathscr P_S\), the multiplier tends to zero for fixed \(Y\). Indeed on expanding by Dirichlet characters modulo \(M\), apply the Beurling mean-value theorem used for (10) to each twist. Our system has positive density by (18) with \(M=8\) and satisfies the Chebyshev bound by construction. A nonzero mean along a subsequence would force a finite square sum on the four copies of every \(p\in S\), exactly the excluded condition.

Inside \(\mathscr P_S\) the multiplier has modulus tending to one in the successive limits. To check concentration, divisibility by each labeled prime of size \(q\) coprime to \(M\) has probability
\(1/q+O_Y(X^{-1/4}(1+\log X)^2)\) by removing the prime and applying (18) to the resulting unit class. The same holds for any fixed product of prime labels of total size at most \(X^{1/10}\), with the same error. For larger sizes the trivial bound \(O_Y(1/q)\) follows from \(\sum_{n\le R}a(n)\ll R\). Apply the small-prime variance proof of (7) to labels of size at most \(X^{1/30}\). Repeated labels, simultaneous distinct copies of the same rational prime, and labels of size \(p^2\) cost \(O(1/Y)+o_Y(1)\), by their summable local probabilities. The larger labels cost \(o_Y(1)\) for fixed \(Y\), by the same Cauchy–Schwarz bound as for (7), since their number per integer is bounded and the tail square sum tends to zero. The only remaining terms are a constant phase and \(n^{i\tau_\xi}\), the latter uniformly close to \(X^{i\tau_\xi}\) as \(Y\to\infty\). Thus the analogue of (11) holds. The convex combination argument after (11) now proves the factor assertion.

**Normalizing the prime maps.** For \(b\in\widehat{\mathbb Z}^\times\) with \(b\equiv1\bmod8\) and \(h\in\mathbb R\), the unitary spectral multiplier
\[
 U(b,h)(\xi)=\chi_\xi(b)e^{ih\tau_\xi}
\]
on \(\mathcal P_S\) is a Koopman automorphism there, interpreted on the probability algebra. The expression is independent of the witnesses by the uniqueness argument following (16). We verify that it is a strong limit of \(T_{p/q}\).

Take a probability spectral type \(\nu\) dominating all vector measures of the factor, obtained as a positive weighted sum from a countable dense set of unit vectors. For \(r\in S\) let \(e(r)=\int|\xi(r)-w_\xi(r)|^2\,d\nu\). By the square sums and bounded convergence,
\[
 \sum_{r\in S,\ r\le R} e(r)/r=o(\log\log R).
\]
For each integer \(k\) large let \(M=8k!\). At scales \(2^j\), look for primes \(q\equiv1\bmod M\) in \([2^j,2^je^{1/k}]\) and \(p\equiv b\bmod M\) in \([2^je^h,2^je^{h+1/k}]\). For fixed \(k,h\), the total reciprocal prime weight in each interval and class is \(\asymp_{k,h}1/j\) as \(j\to\infty\), by the prime number theorem in fixed progressions. There are arbitrarily large \(j\) with an \(e\)-value below \(1/k\) available in both intervals. Otherwise one interval per scale would have every \(e\)-value at least \(1/k\), contradicting the little-oh estimate on summing over \(j\), since the two interval families have bounded overlap. Select \(p,q\) this way tending to infinity as \(k\to\infty\). Then \(p/q\to e^h\), and for each fixed witness eventually \(\chi_\xi(p)\overline{\chi_\xi(q)}=\chi_\xi(b)\). Hence the spectral multipliers converge in \(L^2(\nu)\), and thus strongly on the factor by boundedness and absolute continuity. The inverse multipliers converge as well. Products of bounded tests pass through these limits, proving the assertion.

For \(p\in S\), let \(b_p\) have local components \(p\) away from \(p\) and component one at \(p\). Then \(b_p\equiv1\bmod8\). The normalized Koopman maps
\[
 R_p=T_p U(b_p,\log p)^{-1}
\]
on \(\mathcal P_S\) have \(\|R_pF-F\|_2\to0\) exactly for the vectors in (17), since the discrepancy at primes dividing the chosen modulus vanishes in the integrated limit by bounded convergence. The vectors with this property form a closed invariant subspace with bounded part closed under conjugation, products, and Lipschitz truncations. Thus the bounded part is dense and generates a factor, as claimed.

In an ergodic system \(\mathcal R_S\) is independent of the square-dilation factor by the same Haar-null argument as for \(\mathcal P_A\), using the divergence of reciprocal primes in \(S\). Consequently the fiber proof of (12) gives positive recurrence for every positive set measurable in \(\mathcal R_S\vee\mathcal S\). Fixed exceptional slopes can be omitted since (13) gives a nonconstant rational function of \(s/t\), and each fixed slope of \((s,t)\) has vanishing mass in (15).

## Simultaneous base joinings for affine extensions

Here is a strengthening needed for the edge criterion in `exploration/squares-dynamics.tex`. A single base \(U\) may be either

1. a system with \(L^2(U)\) carried by \(\mathscr P_A\), using (3), or
2. a system whose entire \(L^2(U)\) satisfies (17), using (13) and (15).

For each \(k\) there is an invariant joining of \(k\) copies \(u_1,\ldots,u_k\) of \(U\) such that, for each \(i<j\), a limit of the triple laws has the law of \((u_j,u_j,u_i)\) in this joining. Each individual slope has mass tending to zero. This realizes the whole joining, beyond the numerical bound on pair averages.

In case 1 put \(\mathcal M=\mathcal P_A\cap\mathcal P_C\), a factor by (11). Its spectral set is exactly \(\mathscr M\) from (9), since \(S_A\cap S_C=S\) and by the uniqueness argument after (16) the exponents must agree there. Spectral projections commute and their product projects onto the intersection. In case 2 put \(\mathcal M=U\).

Use \(R\) for the upper scale (\(X\) or \(N\)). For all \(F\in L^2(U)\),
\[
 \mathbb E_{Y;R}\|T_AF-T_BF\|_2^2=o(1).
\]
For \(F\in L^2(\mathcal M)\),
\[
 \mathbb E_{Y;R}\|T_{A/C}F-(Z_R\overline{Z_Y})(T)F\|_2^2=o(1),
 \tag{19}
\]
and for \(F\perp L^2(\mathcal M)\),
\[
 \big\|\mathbb E_{Y;R} T_{A/C}F\big\|_2=o(1).
 \tag{20}
\]
Here \(o(1)\) means the limsup in the upper scale tends to zero as \(Y\to\infty\), and in case 2 the entries are starred. These follow by spectral integration from (7), the one-unstructured-slot argument in case 1 and the integrated version of (16) in case 2. In fact (20) in case 1 holds already at fixed \(Y\). The spectral multipliers \(Z_R\) are defined on \(\mathscr M\) as in (9) and (16). They need not be Koopman automorphisms.

Choose finite increasing lists of bounded tests dense in \(L^2(U)\) in the union, and include their \(\mathcal M\)-projections and differences. At stage \(l\), choose \(k+1\) scales \(R_0<R_1<\cdots<R_k\) recursively so that all errors in these comparisons at \((Y,R)=(R_i,R_j)\), \(0\le i<j\le k\), are at most \(1/l\) for every applicable test in the list. Also request mass at most \(1/l\) for each of the first \(l\) enumerated slopes, possible by the fixed-scale counting bounds. On edges \(0,j\), (19) allows selection of actual ratios \(q_j=A/C\) for which
\[
 \|T_{q_j}F-(Z_{R_j}\overline{Z_{R_0}})(T)F\|_2=o_l(1)
\]
on the projected tests. For simultaneous selection, bound the sum of the squared errors over the finite list by \(1/l\) when choosing the scales. The multipliers and the translations commute and are unitary on \(L^2(\mathcal M)\). By the triangle inequality, \(T_{q_j/q_i}\) therefore acts within \(o_l(1)\) of \((Z_{R_j}\overline{Z_{R_i}})(T)\) on the projected tests.

Start with a random point \(x\) of \(\mathcal M\), form the \(k\) points \(T_{q_j}x\), and take independent conditional lifts to \(U\) given these \(k\) points. This is an invariant joining. Its \(j,i\) pair marginals agree up to vanishing errors on the fixed tests with the \(A,C\) edge averages for scales \(R_i,R_j\), by (19) and (20). Its repeated-coordinate law \((u_j,u_j,u_i)\) then agrees asymptotically with the entire triple law by the endpoint comparison, using bounded products as first-coordinate tests. One may include a countable bounded algebra in the dense family or use \(L^2\) approximation after forming these products. A common subsequential limit on compact models now proves the assertion. All coordinate marginals are fixed, so the comparisons extend by bounded approximation to measurable tests.
