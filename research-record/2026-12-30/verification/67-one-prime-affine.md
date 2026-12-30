# A one-prime test for scalar cancellation in affine models

Verification, draft 2026-12-30 06:03 UTC. This is a proposed consequence of the signed stationary-tower result in scalar-tower.tex. The label action here is the bare square multiplier. General moving labels are outside this claim.

## Hypotheses and conclusion

Let $B$ be an ergodic stationary probability system, $\mathsf C(B\mid\mathbf0)=B$, and $A=\mathcal P(B)$. Suppose there is a set $J$ of odd primes with divergent reciprocal sum such that the spectral parameters of $A$ satisfy, almost surely and for every $p\in J$,
\[
                    \psi_p=1,\qquad \eta_p=\chi(p).
\tag{1}
\]
Here the Euler character at $c$ is $e^{itc_\infty}\prod_p\psi_p(c_{p,\rm unit})\prod_p\eta_p^{c_{p,\rm val}}$, and $\chi$ is the original character on $D$. In particular this allows arbitrary pretentious valuation spectra with no archimedean or unit factors. It also allows archimedean exponent zero and all unit conductors dividing one fixed modulus, by taking $p$ congruent to one modulo that modulus. Condition (1) means that changing a single $p$-component of an Euler parameter by a local value of valuation $k$ acts as $T_{p^k}$ on $A$.

Let $V$ be a countable rational vector space and $K=\widehat V$. Use $X=B\times K$ with product of the base and Haar laws and the action
\[
  (b,x)\longmapsto(T_qb,q^2x+Z_q(b)),\qquad
  Z_{qr}(b)=q^2 Z_r(b)+Z_q(T_r b).
\]
For $v\in V$ write $Z^v_q(b)\in L=\widehat{\mathbb Q}$ for the restriction of $Z_q(b)$ to the rational line $t\mapsto tv$.

Define
\[
 V_0=\{v:\exists\, Y:B\to L,\quad
             Z^v_q(b)=Y(T_q b)-q^2Y(b)\ \text{for every }q\text{ a.e.}\}.
\]
This is a rational subspace. Choose a rational basis, choose transfers for its members, and extend linearly, taking zero on a complementary basis of $V$. Evaluation at frequency one defines a measurable $\Psi:B\to K$. In the coordinates $x-\Psi(b)$ the affine term vanishes at every frequency in $V_0$.

**Claim.** In these coordinates the factor $A\vee\widehat{V_0}$ suffices for the ordinary signed scalar average and $\mathcal H(B)\vee\widehat{V_0}$ suffices for scalar mean square. The latter is the least sufficient factor in either leg for scalar mean square. For any position and any bounded $f=\sum_v f_v(b)e_v(x-\Psi(b))$, scalar mean-square vanishing against all bounded partners is equivalent to the pair test of Corollary scalarDpair on $B$ for every $f_v$ with $v\in V_0$, in the same position. Here $\widehat{V_0}$ denotes the quotient coordinate of $K$. The signed claim also allows fixed grids and sectors.

## Two facts on stationary systems

Every joining of stationary probability systems is stationary, since each factor pulls back into the stationary factor of the joining and they generate. Products with invariant parameters and finite equivariant extensions remain stationary, in the latter case by the finite-rank module criterion. A factor of a stationary system is stationary too. Indeed the larger stationary system viewed as an extension of a factor $Y$ has the base $U=\mathsf C(Y\mid\mathbf0)$, and the preservation lemma for $M(Y\mid U)$ implies that the conditional law of $Y$ over the stationary enlargement of $U$ stays the original one. The enlargement is the entire extension, forcing $Y=U$.

Restriction to a positive invariant set with normalized measure also preserves stationarity by restricting the module approximations over each stage. All applications to subdomains below use such restrictions.

**Homogeneous laws.** A probability on $L$ invariant under $y\mapsto q^2y$ for every positive rational $q$ is a combination of Haar and the point at zero. Indeed on the event that $e_1(y)$ is a root of unity, the same holds at every nonzero rational frequency, and conversely. The event is invariant. At each fixed frequency on this event, raising the value to $(k!)^2$ tends to one and preserves its distribution. Hence the point is zero almost surely there by countability. On the complementary event the quadratic Weyl average of the powers $n^2$ tends to zero at every nonzero frequency, giving Haar by integration and Fourier uniqueness.

Consequently a measurable homogeneous point $Y(T_q w)=q^2Y(w)$ on a stationary probability space must vanish. Otherwise the restriction to its nonzero part would have the Haar dilation system as a factor. That system has $M$ over the trivial factor. Indeed the translates of a nonzero character have frequency $q^2a$ and a separated ratio hits any prescribed value with probability tending to zero. The independent-leg collision estimate follows from the same fact or the uniform bound on the number of zeros of a nonzero polynomial of bounded degree in the sampling box. Finite Fourier approximation gives both estimates. Thus that system has trivial stationary factor by the preservation lemma.

**Affine centres and descent.** Suppose a probability kernel $\kappa_w$ on $L$ over stationary $W$ transforms by
\[
    y\longmapsto q^2y+C_q(w).
\]
If its first coefficient is nonzero on a set of positive measure, some positive invariant domain carries a transfer $Y(T_qw)=q^2Y(w)+C_q(w)$. In fact the unconditional difference of two conditionally independent samples is homogeneous and has positive first coefficient equal to the integral of $|\widehat\kappa_w(1)|^2$. The classification just proved forces positive probability of equality. Thus there are atoms on a positive invariant domain. On this domain take the finite set of atoms of maximal mass.

These choices are measurable using the mass function $(w,y)\mapsto\kappa_w(\{y\})$ and its essential supremum in $y$. Restrict to a positive invariant subset with fixed finite cardinality if necessary. The finite extension choosing two such atoms uniformly and independently is stationary. Their difference is a deterministic homogeneous point, hence zero. The unique maximal atom gives the required transfer. The argument also shows that any nonzero coefficient of this kind permits a unique transfer wherever defined, since the difference of two transfers is homogeneous.

If $C_q$ is pulled from a factor $B_0$ of $W$, the transfer descends to a positive invariant domain of $B_0$. On the relative square $W\times_{B_0}W$ the difference of the two transfers is homogeneous on the invariant event where both exist. The relative square is stationary and this event has positive measure by the conditional square of the domain probability. Therefore the difference is zero almost surely there. Given any base point of positive conditional domain probability outside one null set, the conditional law of the transfer on the domain is a point mass. This gives the measurable descent and the required covariance. This proof does not use ergodicity of $B_0$.

## The signed coefficient on an arbitrary stationary base

For this step permit a nonergodic stationary base $B_0$ whose pretentious factor satisfies (1), and a scalar solenoid-valued cocycle $Z$ over $B_0$. Write $s=P_1/P_3,t=P_2/P_3$. Suppose for some bounded tests $F_i$ the expression
\[
 \mathbb E_N\int F_1(T_s b)F_2(T_t b)F_3(b)
             e_1(Z_s(b)+Z_t(b))\,db
\tag{2}
\]
fails to tend to zero, on the ordinary triangle or a fixed grid and sector. We show that $Z$ has a transfer on a positive invariant domain of $B_0$.

Take a nonzero subsequential limit, recording the full local slope $\theta$, the states $(b_1,b_2,b_3)=(T_sb,T_tb,b)$ and the solenoid point $z=Z_s(b)+Z_t(b)$. Use compact models for the base and bounded measurable approximation in individual coordinates using fixed marginals.

The law of the base triple given the slope is the relatively independent lift from the corresponding $A_0=\mathcal P(B_0)$ triple. Indeed the signed stationary theorem on $B_0$ allows projection of all three tests, also after each additional fixed grid or sector restriction. Finite slope tests reduce to such restrictions, up to the small common-valuation exceptions. The pretentious triple itself has law
\[
    \big(S_{d_X(\theta)}w,\ S_{d_Y(\theta)}w,\ y\big),
\]
where $(w,y)$ has a fixed joining law independent of $\theta$. Ergodicity of the base is unnecessary for this display. The common drift approximation through the formula in scalar-shifts.tex uses only fixed marginals and spectral support. Its later discussion of ergodic components is unnecessary here.

Write $\nu\ll\mu_\Theta$ for the slope law, allowing fixed grids, and write $J_\theta$ for the indicated independent lift to $B_0^3$. We may define $J_\theta$ by the same formula for the entire ambient law $\mu_\Theta$. To obtain the individual Euler shifts outside the support of $\nu$, couple ordinary unrestricted samples to their centered limit in the maximal spectral space of $A_0$ and compare them with the same fixed reference sequence chosen for the restricted average. The common centering still cancels, so the strong limits are automorphisms there. The joining $(w,y)$ can be kept unchanged. The law $\mu_\Theta(d\theta)J_\theta$ is stationary by the joining property, since $\theta$ is invariant and each base marginal is $B_0$.

By the cocycle identity the conditional kernel of $z$ transforms at time $q$ by
\[
  z\longmapsto q^2z+Z_q(b_1)+Z_q(b_2)-Z_q(b_3).
\tag{3}
\]
Indeed $Z_s(T_q b)=q^2 Z_s(b)+Z_q(T_s b)-s^2Z_q(b)$, similarly for $t$, and $s^2+t^2=1$. The law passes to the limit by testing characters of $z$ and bounded functions of the individual base coordinates, since each new factor contributed by (3) involves only one such coordinate. The joint law over $\nu$ is stationary by the same joining argument.

Nonvanishing in (2) ensures the conditional first coefficient is nonzero on a set of positive measure. Thus (3) has a measurable transfer $H$ on a positive invariant set $E$. Restrict to $\{d\nu/d\mu_\Theta>0\}$ and extend $E$ by the empty set on the other slopes. The resulting set has positive ambient probability and the transfer identity holds on it for the ambient law as well.

### Two distinct one-prime changes from a common sample

For sufficiently large $p\in J$ let $A_p$ denote the local slope event $v_p(s)=1,v_p(t)=0$, and let $B_p$ denote the event that both valuations are zero. The two simple zeros of $s$ at zero and infinity give
\[
   a_p=\Pr(A_p)=2(p-1)/(p(p+1)),\qquad b_p=\Pr(B_p)=1-O(1/p).
\]
Take an ambient sample $(\theta,b_1,b_2,b_3)$. Independently at every such $p$ draw a replacement local slope from its law on $A_p$, obtaining $\theta^{(p)}$ by changing just that coordinate. Use the replacement only when the original local slope was in $B_p$. On this event,
\[
       J_{\theta^{(p)}}=(T_p\times I\times I)_*J_\theta
\tag{4}
\]
almost surely. Indeed the two centered Euler products differ by just the changed local factors. Condition (1) gives $T_p$ on the first coordinate and the identity on the second. Their original marginals have the needed absolute continuity, so the simultaneous product comparisons are justified. Equivariance of the original conditional laws over $A_0$ gives (4) for the entire lifted triple.

The probability that $\theta$ is locally in $B_p$ and $(\theta^{(p)},T_p b_1,b_2,b_3)\in E$ is
\[
                    (b_p/a_p)\,\Pr(E\cap A_p),
\]
by (4) and independence of the local slope coordinates. The sum of these probabilities is infinite. Indeed the events $A_p$ occur infinitely often almost surely by the second Borel–Cantelli lemma, so $\sum_p\Pr(E\cap A_p)=\infty$ on integrating over the positive-measure event $E$. Also $b_p/a_p\ge1$ for large $p$. In particular some two distinct primes $p,r$ have simultaneous success with positive probability. This step requires no near-identity estimate for $T_p$ on the other factors of $B_0$.

The enlarged space including the two random replacement slopes is stationary, with invariant slope coordinates. On the joint success event subtract the two transfer equations. For any $d\in D$ the identity
\[
      Z_d(T_p b_1)=p^2 Z_d(b_1)+Z_p(T_d b_1)-d^2 Z_p(b_1)
\]
shows that
\[
 \frac{H(\theta^{(p)},T_p b_1,b_2,b_3)
       -H(\theta^{(r)},T_r b_1,b_2,b_3)-Z_p(b_1)+Z_r(b_1)}
          {p^2-r^2}
\]
is a transfer for $Z_d(b_1)$. Division here is a well-defined automorphism of the full solenoid. The descent just proved therefore gives the claimed transfer over a positive invariant domain of $B_0$.

## The additional pretentious spectrum on the independent square

We show that the Euler identities used in (4) still hold on $\mathcal P(B\times B)$. This is needed since that factor may be larger than $A\times A$. Here we use ergodicity of $B$.

For every nonzero spectral subspace $H_\gamma$ on the coset $\gamma\mathscr P$ in $L^2(B)$, it is an invariant $A$-module of fibre dimension one. Indeed bounded members are dense by the coset projection bound, their pairwise products $f\bar g$ lie in $A$ by the circle twist argument, and they are stable under bounded $A$-multiplication. On each fibre all members of a countable generating family are proportional, since any nonzero member has constant positive fibre modulus. The support of the module is invariant and hence conull. Any commuting unitary on this module covering the identity on $A$ is therefore scalar by ergodicity.

The full pretentious spectral subspace on $B\times B$ is
\[
        \bigoplus_{\gamma\mathscr P}
                     H_\gamma\otimes\overline{H_\gamma},
\tag{5}
\]
identifying the conjugate second Hilbert space by complex conjugation. To see this use a maximal spectral probability on $L^2(B)$ and the quotient of two independent spectral variables. The measure of pairs whose quotient lies in $\mathscr P$ and whose individual coset has mass zero is zero by Fubini. All remaining pairs in this set have both variables on the same positive-mass coset, of which there are countably many. The product spectral theorem gives (5).

Fix $p$ and one of the coupled local changes in (4), and take either of the two ratios $l=s,t$. Write $k=1,0$ respectively. For the shifted quotient parameter $c=c_l(\theta^{(p)})-c_l(\theta)$ we know the multiplier on $A$ equals $T_{p^k}$. For the twisted representation
\[
           R^\gamma_q=\overline{\gamma(q)}\,T_q|_{H_\gamma}
\]
the multiplier $\Phi_{R^\gamma}(c)$ is a commuting unitary covering this same base map.

For details take the ordinary centered strong approximation in scalar-shifts.tex with one measure dominating the maximal types of $A$, all the countably many $R^\gamma$ and the pretentious part of the square. The multipliers in that approximation are functions of the actual sample and centered by the common prescribed prime sum. Given a pair of limiting slopes with absolutely continuous individual laws, draw approximating sequences by the conditional laws of this coupling over each slope separately. Both sequences inherit the almost sure convergence because their individual slope marginals are absolutely continuous. On taking the quotient of their actual $l$ values the centering cancels. Thus for a common sequence $d_n$ of rational times the operators $T_{d_n}$ converge strongly on $A$ to $T_{p^k}$, $R^\gamma_{d_n}$ on $H_\gamma$ converge strongly to $\Phi_{R^\gamma}(c)$, and $T_{d_n}\otimes T_{d_n}$ converge on the pretentious square to its multiplier at $c$. This construction uses the two slope marginals, even when the coupling itself is singular. The base multiplier identity for $R^\gamma_{d_n}$ passes to the limit, since the base multipliers remain uniformly bounded and converge in $L^2(A)$.

It follows that $\Phi_{R^\gamma}(c)$ differs from $R^\gamma_{p^k}$ by a unit scalar. On $H_\gamma\otimes\overline{H_\gamma}$ these scalars cancel, as do the original twists by $\gamma$. Therefore the square multiplier at $c$ equals $T_{p^k}\otimes T_{p^k}$ on every summand of (5). This gives exactly (4) for $B_0=B\times B$ by using its own pretentious factor and drift joining. Only (4) was needed in the signed proof, so it applies to this nonergodic base. Stationarity is automatic by the joining property.

## Mean square and the coefficient criterion

For a fixed $v$ write $Z=Z^v$. If the scalar integral in (2) before averaging has nonvanishing mean square, its average on the independent square is a nonzero signed term of type (2) for the cocycle
\[
              \Delta_q(b,b')=Z_q(b)-Z_q(b').
\]
By the previous step $\Delta$ has a transfer on a positive invariant set $E\subset B^2$. Choose $d=2^k\ne1$ with $E\cap(T_d\times I)^{-1}E$ of positive measure by recurrence of the first-coordinate probability transformation. Subtract the two transfer identities there, using
\[
   \Delta_q(T_db,b')-\Delta_q(b,b')
       =(d^2-1)Z_q(b)+Z_d(T_q b)-q^2 Z_d(b).
\]
After subtracting the displayed coboundary and dividing by $d^2-1$, a transfer for $Z$ on that domain results. Descent to $B$ and ergodicity of $B$ give a global transfer. Therefore every noncoboundary coefficient tends to zero in scalar mean square. This argument requires no ergodicity of the square.

Finally, on any three fixed Fourier modes the Haar integral forces
\[
                s^2 v_1+t^2 v_2+v_3=0 .
\]
Outside the matched triples $(v,v,-v)$ this has density zero, since $s^2+t^2=1$ and $s^2$ can then take at most one value. Each exceptional level has vanishing density on any fixed grid and sector by the polynomial zero bound. The matched contribution has the form (2) with cocycle $Z^v$. By the mean-square conclusion it suffices to retain $v\in V_0$, and on these labels the chosen single gauge removes every translation. The remaining terms are the ordinary scalar expressions for the three coefficient functions on the stationary base. The scalar theorem on that base gives the asserted signed reduction to $A$ and mean-square reduction to $\mathcal H(B)$.

For a single designated input, finite Fourier sums in the two partner slots permit the exact extraction of each indicated coefficient, by choosing the matched partner labels. If the other two labels coincide in the required signed sense, the remaining label is the prescribed $v$ for every sample, so this necessity does not require truncating the designated input. Conversely approximate all three inputs by bounded finite Fourier sums, for instance by convolution with normalized squares of sums over a Følner sequence of finite subsets of $V$. The approximants retain the supremum bound and converge in $L^2$. Their coefficients are scalar multiples of the original ones and hence inherit each required vanishing test. Telescoping with the bounded partners gives errors uniform in the parameter pair. This proves the individual criteria, and the same approximation extends both factor reductions to all bounded functions. In either leg the coefficient pair tests are exactly absence of $\mathcal H(B)$ components. Thus the null space on bounded inputs is the orthogonal complement of the displayed mean-square factor, and testing bounded functions centered over any competing sufficient factor proves minimality.

## Scope

The crucial arithmetic comparison changes one prime at which the base responds solely through the local valuation in the specified way. It does not cover a nontrivial archimedean component of the pretentious spectrum in general, arbitrary normalized motion of labels or the additional compact-orbit ambiguity of a general quadratic factor. The proof of the mean-square claim explicitly accounts for the new pretentious spectrum on $B\times B$ via (5).

