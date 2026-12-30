# Review of the real-height cocycle criterion

Verification, 2026-12-30 05:46 UTC. The three texts under review are squares-real-height, squares-height-cocycle and squares-height-application in exploration/simplification-dec30. The separate prime-height result was reviewed in note 56.

## Real translations and the sparse blocks

The refined blocks are possible with the same exponent bound. In the $L_+$ construction write $v$ for the variable called $s$ in the lower sieve and $t$ for its fixed integer. Then $u=v^2-bt^2$ and the second intermediate variable is $vt$. Hence $n/m\sim2t/v$ and $\delta\sim8t/v$ for each fixed prescription. For a fixed block index $j$, the first $j$ prescriptions and the $j$ intervals have a common sufficiently large threshold. Consecutive intervals are separated by a factor at least four between any two values of $v$. The asymptotic errors preserve a factor two. All constants depending on the block can be absorbed into $N^{D+1}$ on taking $N$ sufficiently large. The cutoff $N^\theta$ still suffices and the number of auxiliary factors with multiplicity is at most $B_0$. The extra number of realizations costs at most $B_0j^2$ distinct primes before padding, allowed by the specified later threshold for the counting function.

For a finite list of functionals, the choice of $a$ by exponents $b^i$ avoids finitely many nonzero polynomial roots. On a fixed late block the at most $K_0$ possible centres for each letter give a number of triples of centre sums bounded just in terms of $B_0,K_0$, regardless of their sizes. The error in the two weighted ratios is bounded by $4B_0\|\lambda\|$ since $s^2+t^2=2$. For each fixed functional and triple of centres, the affine expression $U$ advances by more than $8M_1$ as $n$ increases by one. Thus at most one $n$ is forbidden. On choosing an allowed $n$, the interval of possible values of $|\delta W|$ when $|U+\delta W|\le M_1$ has endpoint ratio at most $5/3$. At most one of the separated scales can qualify. This proves the two pigeonhole steps with the advertised quantifiers.

At a fixed label triple the Haar relation outside disappearing base wrap-around arcs is affine in $\delta$. A nonidentical relation cannot persist along positive $\delta\to0$. The persistent alternatives are thus exactly $(v,v,-2v)$, with the phase written in the text. On the vanishing subgroup the logarithmic part tends to zero and the remaining part is identically zero on the selected times. On the complement the absolute value of the real coefficient tends to infinity. Substitution $w=e^{2u}$ reduces its weak cancellation to the ordinary Riemann–Lebesgue lemma. In the claimed limit law the independent $x,y$ force these same two linear relations and $z$ forces $v$ into the subgroup. The common event has positive mass by continuity at $y=z=0$ in translation of the two indicator functions. The action formula composes since $b_{qr}(u)=b_r(u)+b_q(T_ru)$ and $q^2e^{2(u-j-b_q(u))}=e^{2(T_qu-j)}$.

## The smaller solenoid and primitive norms

Write $S=L_\pm$, $R=\mathbb Z[1/p:p\in S]$, $L_S=\widehat R$. The $n$-torsion is dual to $R/nR$, which is cyclic of order equal to the part of $n$ outside $S$. The real embedding is injective by unbounded allowed denominators and has no nonzero torsion element. Its sum with the countable torsion subgroup has unique Borel coordinates. The exceptional subgroup test from squares/affine-obstruction.tex still applies, since every prime denominator used belongs to $S$. In particular if an integer multiple of a point is exceptional, so is the point, by the division congruence away from the divisors of that integer. This argument only uses a given preimage. Clearing denominators gives the assertion also for every nonzero scalar in $R$.

In the preceding rectangular box, the congruences prevent all primes up to $j$ from dividing both coordinates. For $p>j$ the unconditioned probability is at most $(1/p+O_j(1/B))^2$, and summation up to $2B$ leaves $O(1/j)+o_j(1)$. A primitive pair gives an odd norm with all prime divisors in $S$ because $Q(m,n)=(m+n)^2-2n^2$ and $n$ is a unit at any such divisor. In the quartic sum one may remove primitivity of the numerator at the preceding cost. The resulting scalar $q^2$ remains in $R$ even though $q$ itself might leave $D_S$, because the denominator norm remains primitive. The argument uses just the character $e_{q^2}(y)$ at this stage. The homogeneous transport was applied only at the primitive pair times.

For each fixed $j$, a large average over the unconditioned numerator forces a bounded list of rational congruences $a_{p^2}(y)\equiv l/(h(j!)^4)$ for every sufficiently large prime divisor of the denominator norm. This follows from the degree-four inverse estimate, since the numerator progression has length $\gg_j B$ and the denominator norm squared is $O(B^4)$. The avoidance probability for each of these rational choices tends to zero by the divergent reciprocal sum of its exceptional primes and the two root lines for the norm. Conditioning the denominator on primitivity preserves the conclusion since its conditioning probability remains bounded below. Thus the double limit with $j$ last has the required vanishing for every nonexceptional point. The reverse Fatou bound is enough to integrate this double limit against any finite measure. Since $\log q=O(1/j)$ uniformly on the boxes, ordinary translation continuity proves the rigidity bound on the line. Testing all frequencies $b\ne0$ is legitimate by the preimage observation for $by$. Vanishing on every nontrivial character identifies the restricted homogeneous measure as a multiple of Haar.

On the exceptional subgroup subtract the embedded real coordinate. For the remainder $w$ each evaluation is a root of unity, and the cut index $h_p(w)$ transforms by $-2v_p(q)$ for $p\in S$. Finite cut index on a part of positive kernel mass over positive Lebesgue measure would give the same additive transformation law for its conditional median. The domain is invariant, hence conull by dense translations. The median is invariant under the subgroup generated by two primes of $S$ different from $p$, which is also dense in logarithms, so it must be constant. The time $p$ contradicts this. The countability of $S$ now excludes all such finite indices simultaneously.

For $d$ supported on $S$, any nontrivial $p$-part of $e_{1/d}(w)$ with $p\in S$ would survive raising to $d/p^{v_p(d)}$, giving the forbidden $p$-part at a power of $p$. Thus the order of $e_{1/d}(w)$ is coprime to $d$ and equals the order of $e_1(w)$. The latter order kills $w$ on all of $R$. This proves the torsion conclusion. For a deterministic homogeneous function the Haar part vanishes by nonatomicity, its real coefficient divided by $e^{2u}$ is invariant, and its torsion order is invariant. The kernel of the action on this one finite torsion group has finite index, hence dense logarithms. The torsion coordinate is therefore constant and fixed in particular by $7^2$, giving the factor 48.

## The affine centre and its lift

The squared modulus of the first Fourier coefficient is the first coefficient of the homogeneous difference law. Positive modulus on a positive-measure set therefore forces positive probability of differences in the sum of the real and torsion parts. A fixed positive integer $N$ clears that torsion on a positive-probability part by countability. The resulting property of positive probability of a difference in the real subgroup is invariant since $q^2$ is an automorphism on $L_S$ carrying the subgroup onto itself. Hence it holds almost everywhere.

For the resulting laws there exists a coset of positive mass by integrating the mass of the coset of a sampled point. The maximum of positive such masses is attained by finitely many cosets since they are disjoint. The text's conditional mass formula and lower median produce a measurable uniform finite law on their centres. These operations require only the Borel equivalence relation on pairs. The lower median is covariant under increasing affine maps. Differences of these finitely many centres have homogeneous finite-support law and are consequently carried by the real plus torsion subgroup. The least common multiple $N'$ of the orders of their torsion components is measurable, finite and invariant since $q^2$ preserves torsion order. Multiplication by $N'$ leaves one real coset and taking its median yields the transfer $Y$ on $L_S$ with multiplication $M=NN'$.

At this point the full-time hypothesis enters. For every positive integer $n$ the discrepancy $D_n$ satisfies
\[
   D_n(u+\log q)=q^2D_n(u),\qquad
   D_{nm}(u)=D_n(u+\log m)+n^2D_m(u)
\]
for $q\in D_S$. The first identity uses commutation of the two transports by $n$ and $q$, and the second uses the cocycle rule. Neither requires multiplication by $n$ to be invertible on $L_S$. After clearing the factor 48, injectivity of the real coordinate gives
\[
 48D_n(u)=\iota(a_ne^{2u}),\qquad
 a_{nm}=m^2a_n+n^2a_m.
\]
Thus $a_n/n^2$ extends uniquely to an additive homomorphism on positive rationals and vanishes on $D_S$. The sign of the correction $Z'_q=48MZ_q+\iota_\infty(a_qe^{2u})$ is positive. This restores the projected transfer at all integer times.

For the actual lift, write $v=u-\log n$. Replacing $(b,n)$ by $(bm^2,nm)$ in the stated character prescription multiplies the first factor by $e_{-b}(\rho Z'_m(v-\log m))$, using the projected transfer at $m$. It multiplies the second factor by its inverse, by the cocycle at $nm$. Thus the prescription is independent of denominator and additive at a common denominator. Every rational is available since integer $n$ can be taken arbitrarily divisible. Evaluating the covariance at $b/n^2$ then uses the projected transfer at $q$ and the commutation identity in the text. On $D_S$ the correction vanishes. Division in $\widehat{\mathbb Q}$ is unambiguous, so the transfer for $Z$ follows.

There is a minor strengthening. The final covariance of $\widetilde Y$ for $Z'$ is valid also for every positive integer $q$, since $q^2 b\in R$ for all such $q$ and the projected transfer at every positive integer has already been proved. By inversion in $L$ this gives covariance on all of $D$. Thus any full-time cocycle with the indicated nonzero coefficient differs from a global coboundary by an embedded real cocycle $q^2 e^{2u}c(q)$, where $c:D\to\mathbb R$ is additive and vanishes on $D_S$. The same global decomposition follows for a cocycle that is a coboundary on $D_S$ by starting with the projection of a transfer on that subgroup.

## Mean cancellation and the squared modulus

For the normalized cocycle $W_d=d^{-2}Z_d$ one has
\[
  W_{qd}(u)=W_q(u)+q^{-2}W_d(u+\log q).
\]
Consequently a weak limit kernel of $-\rho W_d$ satisfies the positive affine kernel identity after multiplying by $q^2$ and moving the other term to the opposite side. The space $L^1(\mathbb R;C(L_S))$ is separable and the kernels are uniformly bounded in its dual. Testing the constant function on $L_S$ fixes total mass at one almost everywhere. Measurable translations of the compact coordinate define valid bounded operations on this test space. The first Fourier coefficient of any limit must vanish by the centre lemma in the noncoboundary case. This proves cancellation for every $L^1$ test.

For the squared modulus, the exceptional set $A$ of translations is a subgroup even when the transfer at each translation is chosen separately. A measurable subset of positive measure would imply $A=\mathbb R$ by Steinhaus. At $\log 7$ the identity
\[
  Z_q(u+\log7)-Z_q(u)
  =48 Z_q(u)+Z_7(u+\log q)-q^2Z_7(u)
\]
would make $48Z$ a coboundary on $D_S$. In the full solenoid this implies the same for $Z$, excluded by hypothesis. The proof never needs a measurable choice of transfers as a function of the translation parameter. Indeed the set of failure of convergence of the complex integrals is measurable, and away from the null set where the product of the two $L^1$ tests is not integrable in $u$, it is contained in $A$. The dominating function of the shift has integral $\|f\|_1^2$ by Tonelli. This verifies the mean-square argument.

## Application to the suspension

In the suspension, $u-j$ encodes the initial base and label. A general translation at time $q$ in the output slot $j$ has initial height $u-j-b_q(u)$, which advances by $\log q$ under time $q$. Thus the stated cocycle and the suspension rule have the same composition law. The finite rational combination $Z^v_q$ is again a full-time cocycle. The set of labels for which the restriction is a coboundary is a subgroup. At such a label, $s^2+t^2=2$ cancels the fixed value of the transfer in the phase, leaving two small translations, which tend to zero locally in measure.

For a word $r=r_1 p r_2$ the contribution after multiplication by $b^2$ is $(br_1)^2 Z_p(h+\log r_2)$. For $r=r_1 p^{-1}r_2$ the term is
\[
 -(br_1/p)^2 Z_p(h+\log r_2-\log p).
\]
In each case the indicated compactness constraint is exactly $|\log(br)|\le1$. The fixed translated arguments $-j$ of the finitely many labels can be imposed after applying compactness. The total number of letters is bounded by $B_0$ because the sieve bounds all three auxiliary factors jointly.

Consequently the residual phases on $[0,1]$ admit fixed finite $L^1$ nets before the prescription integer $a$ is chosen. The reciprocal boxes with exponents in $[-k,0]$ on the first $k$ primes of $S$ are Følner, so the mean-square theorem and a union bound choose one $a$ handling all finitely many listed tests and residual net points. For this fixed $a$ one can pass arbitrarily far out in the prescribed block subsequence. Then $r_1\to1/a$ gives the first term $Z^v_a(u-\log a)=-W^v_{1/a}(u)$ up to vanishing local error. All net estimates are uniform before this last choice. The diagonal selection and the limiting Haar law therefore follow exactly as in the real case.

**Conclusion.** The unrestricted inverse statement for mean cancellation holds under the full-time cocycle hypothesis by the argument given. The suspension recurrence application separately uses the specified compactness for the sparse blocks. I find no logical gap in these three chapters.


## Sources at 05:48 UTC

```text
699c157d61fade1ca5bd651890bfebef4b8bad58a91a01028e176fed0f39d895  exploration/simplification-dec30/squares-real-height.tex
713cc20b26f71e1820577148133258f0a5a2f654bb27db9f7dc28110fefede04  exploration/simplification-dec30/squares-height-cocycle.tex
f179fdee7769ab8c54080d5baf0b7bb5a304f307d2e5ff86a68082ed1eb551e0  exploration/simplification-dec30/squares-height-application.tex
ad84d7b1b036876797f3eb00733ccfefc1e6b0d03dfa2f4185ec1e0e47db9d2e  squares/affine-obstruction.tex
95e1ecba00abc4e7fce57cd28d81f9162f84bcb166d1e1386559930ce2dcfbb5  squares/normalized-affine.tex
d33db686de78e61e38de3d8d49bc4bdf60ebb46b2b990b0557fdc2624458235e  squares/brun.tex
```
