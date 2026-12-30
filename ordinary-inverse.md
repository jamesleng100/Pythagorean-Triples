# An inverse theorem for the ordinary Pythagorean average

**Research draft, 30 December 2026.** These are proposed results from short papers and the [full manuscript](pythagorean-triples.pdf). The [work log](work-log.md) records internal checks. Independent verification is still needed. The [short finite-colour proof](finite-colours.pdf) uses a different, weighted average and does not rely on these new claims.

## Why one exact factor can fail

In the [three-page counterexample](no-exact-factor.pdf) ([TeX](no-exact-factor.tex)), let $h$ be the hypotenuse input. Its scalar averages vanish against every pair of bounded partners exactly when

$$
    \mathbb E(h\mid X_1)=\mathbb E(h\mid X_2)=0
$$

on a product of two independent mixing flows. The same criterion works in scalar mean square. Every function of either individual coordinate belongs to the orthogonal complement of this null space. Their products can lie in the null space. Thus the orthogonal complement does not consist of all functions measurable on any one factor.

The common displacement of the two legs visits each coordinate axis arbitrarily far out, and at least one coordinate always escapes. Mixing kills the products of two centred functions. In more coordinates, formula (1) realizes any nonempty family of coordinate sets closed under taking subsets. This does not preclude sufficient factors, characteristic subspaces, or exact tests using weak limits.

## Arbitrary commuting sequences

The [realization theorem](commuting-sequences.pdf) ([TeX](commuting-sequences.tex)) explains one difficulty in evaluating weak operator limits. Take any commuting sequence of invertible probability transformations with Koopman operators $V_j$. Theorem 1.1 constructs a multiplicative action all of whose spectrum pretends to one. It gives fixed maps $J,K$ with

$$
 \limsup_N\left|\mathbb E_{1\le n<m\le N}\int T_{2mn}Jf\cdot
                   T_{m^2+n^2}\overline{Kg}\right|
          =\limsup_j|\langle V_j f,g\rangle|.
$$

For the hypotenuse input $\overline{Kg}$, vanishing against all bounded partners in either scalar problem is equivalent to $V_j^*g\rightharpoonup0$. The construction uses successive small shifts on primes congruent to three modulo four, whose weighted means can be prescribed and whose fluctuations have small summable first moments. Suspension gives the desired transformations at integer displacements. Section 5 identifies connected weak cluster sets exactly.

In Section 6 one event of measure $1/2$ suffices, with all three pair averages tending to $1/4$. In Section 7 a different construction makes independence exact at all distinct pairs and all non-Pythagorean triples. Corollary 7.2 gives a set of integers with these intersection densities on a single multiplicative Følner sequence. The cluster interval for the ordinary averages of triple densities can be any closed subinterval of $[0.124,0.126]$. This varies the all-in-one-set count. The sum for that set and its complement remains $1/4$.

## Individual inputs and pairs

The [12-page paper](individual-inputs.pdf) ([TeX](individual-inputs.tex)) is the most direct statement of the proposed spectral tests. The proofs depend on the earlier reductions listed below. They concern the ordinary scalar correlation $C_{m,n}$ on the triangle $1\le n<m\le N$, with the legs in slots 1 and 2. The scalar mean square is the average of $|C_{m,n}|^2$.

**A single reference at each scale.** Extract phase-orbit coefficients as in [the descent paper](stationary-descent.pdf) and use the compact extension in §2 of the new paper. This gives three corrected profiles $G_i$. Let $P$ project onto the sum of the spectral subspaces for individual cosets of the pretentious characters. Use global cosets, even on a nonergodic space. A single reference sample $(s_N^0,t_N^0)$ for each $N$ suffices. Write $\mathcal M$ for the weak operator cluster points on the range of $P$ of

$$
          M_N F=e_r(\pi(\mathcal V'_{s_N^0}+\mathcal V'_{t_N^0}))\,
                         T_{s_N^0}F .
$$

The references can be chosen independently of all three inputs. For two independent samples the common part of the displacement cancels. The difference has a strong limit in local measure, using §8 of the [signed draft](signed-profiles.pdf) at the large primes. This gives fixed operators depending on a slope variable $\theta$. By Theorem 1.1 the signed average uses just the pretentious spectral subspace in the angular formula (2). Scalar mean square adds the squared contributions from the separate pairs of cosets.

**A leg and the hypotenuse held fixed.** In Theorem 5.1 on page 7 take the conditional squares of $PG_i$ and $M^*\overline{PG_3}$ over the pretentious factor, for $i=1$ or $2$. Both can be read on the lower factor $W$ of the original orbit bundle. Shift the first square by the corresponding relative slope transformation and integrate its product with the second over the state and slope. This is positive for some $M\in\mathcal M$ exactly when a bounded partner in the other leg can give positive upper scalar mean square.

The converse uses an identity before taking limits. Admissibility means membership of a frequency in an additive subgroup. If $r$ and $s^2r$ are admissible at the initial orbit, then so is $t^2r=r-s^2r$. Formula (21) uses this to put the adjoint vector in the space of coefficients coming from the missing leg. A countable dense list of actual partners then detects every nonzero overlap.

**Individual inputs.** For the hypotenuse the seminorm is $\sup_{M\in\mathcal M}\|M^*\overline{PG_3}\|_2$. For either leg it is $\|\mathbf1_B PG_i\|_2$ for the same set $B\subset W$ constructed on page 9. Each seminorm vanishes precisely when the corresponding input gives cancellation against all bounded partners in scalar mean square. The end of §5 gives the signed projection test. Evaluating $\mathcal M$ in general is still open. None of these statements assumes convergence of the original averages.

**Any two fixed inputs.** Proposition 6.1 gives one line of functions over $W$ for each coset in the input and one common output line for all the corresponding weak adjoints. Formula (27) writes the scalar coefficient entirely on $W$. For two fixed legs, multiply their shifted coefficients by the fixed slope phase and apply the adjoint of the operator $R_{M,cd}$ on $W$. In Theorem 7.1 sum the squared norms over coset pairs and integrate over slopes. This detects precisely when one bounded hypotenuse input can give positive upper mean square. For a signed average use the identity cosets and integrate **before** taking the norm.

**Optimal size.** Page 12 pulls the vectors back to the original probability space. For a remaining input with $L^2$ norm at most one, the best upper mean square is the supremum of positive trace-class operator norms. For inputs bounded by one the corresponding root mean square uses an $L^2$ to $L^1$ operator norm. The extremal partner may depend on the selected subsequence. It is held fixed across all slopes.

## Signed averages after changing coordinates

In the [signed averages draft](signed-profiles.pdf) ([TeX](signed-profiles.tex)), start with the profiles $G_i$ and translation $\mathcal V$ of the [descent paper](stationary-descent.pdf), with auxiliary prime units as in the [procyclic note](procyclic.pdf). Work on an ergodic component where the three states and the displacement $\Delta=\mathcal V_s+\mathcal V_t$ have joint compact return.

* **For fixed coordinates**, Theorem 1.1 retains the pretentious subspace of the action twisted by each finite list of local frequencies. Take their closed sum. The factor this gives for the signed average is an extension of the pretentious factor by a procyclic group.
* **If the coordinates can change**, Proposition 11.1 adjoins at most one circle per prime height to the pretentious base and changes the translation by a compact correction. Transfer that correction into the three profiles. On this new space ordinary pretentious projection suffices for signed averages. The sum of the individual cosets of the pretentious spectrum suffices for scalar mean square.

The main issue is simultaneous control of the large primes. The concentration theorem below gives an open subgroup of good twists at each prime. A conditional Fourier bound on the probability of integrality forces their depths to define a single compact lattice at almost every state. Sections 4–8 compare idealized slopes with actual integer samples. This lets the proof in §10 replace a condition at infinitely many primes by a varying function of the initial base point alone.

The projections are applied **after** extracting orbit coefficients and adjoining compact variables. Their sufficiency does not show that every nonzero projection can be detected by a pair of partners. In particular the result does not assert that projection to the pretentious factor of the initial action suffices.

## Concentration on the Pythagorean conic

The [arithmetic paper](concentration.pdf) ([TeX](concentration.tex)) can be checked independently of the ergodic arguments. Write $s=2mn/(m^2+n^2)$ and $t=(m^2-n^2)/(m^2+n^2)$ with $1\le n<m\le N$. If $g$ is completely additive, when can a translate of a fixed ball catch a positive proportion of $s^2g(s)+t^2g(t)$ along a subsequence?

- For real values the proposed criterion is that for some $c\in\mathbb R$, the sum of $\min(1,|g(\ell)-c\log\ell|^2)/\ell$ over primes $\ell$ converges. Both legs then have the same deterministic centring given in (3).
- For $\mathbb Q_p$ the proposed criterion is that $g(\ell)$ stays bounded off a set of primes of finite reciprocal sum. No centring is needed.
- In either case the single difference $g(s/t)$ is tight on the full sequence. Theorem 6.1 characterizes exact cubes for the torsion-valued function $n^2g(n)$ by the condition $M\ell^2g(\ell)=0$ outside a sparse set, for some fixed $M$.
- Theorem 7.1 gives a criterion at all finite places together. At primes $p\equiv1\bmod4$, both legs can have poles. The local condition at those primes includes a logarithm of the unit part and a summable series of defects indexed by pairs of primes. For the full adeles, Corollary 7.2 combines this with the real criterion and distinguishes translated from fixed compact sets.

Norm-preserving rotations remove the common denominator and the unknown centre. Directional differences give many additive cubes for $n^2g(n)$, scaled by $N^{-2}$ in the real case. The argument uses [Manners’ Theorem 1.3.3](https://arxiv.org/pdf/1811.00718#page=5) and the [one-variable Green–Tao quantitative Leibman theorem](https://arxiv.org/pdf/0709.3562#page=13). Section 3 treats all fixed integer dilations in one nilmanifold. This gives a uniform estimate for coincidences at two dilations even when the coefficients of the approximating polynomial grow with $N$.

## The procyclic factor

The [eight-page note](procyclic.pdf) ([TeX](procyclic.tex)) starts from the corrected profiles in [Section 8 of the descent paper](stationary-descent.pdf). It proposes a sufficient factor that can be described by ordinary unitary representations. All statements on arbitrary systems depend on the earlier reductions listed below.

On each ergodic component adjoin the unit coordinates at the primes with a height. The resulting system is called $X$ in the note. Divide the local component of the adelic cocycle by the transported square scale to get an additive cocycle $D_{p,q}$. For finitely supported $p$-adic frequencies $\alpha$, twist the action by $\prod_p\psi_p(\alpha_p D_{p,q})$. Let $\mathscr H_\alpha$ denote the closed sum of the individual pretentious coset spaces for this representation.

- Each nonzero $\mathscr H_\alpha$ consists of the functions in $\mathscr H_0$ multiplied by a single modulus-one function. Two such spaces are equal or orthogonal.
- On every component with finite displacement mass, at each prime all sufficiently small frequencies give the original space. This follows by changing just the local slope, then applying the invariant-function theorem to a circle extension.
- The contributing spaces together add a compact rotation extension to the coset factor. Its dual embeds in $\mathbb Q/\mathbb Z$. Theorem 1.1 permits projection onto this factor in any one slot with vanishing scalar mean-square error. It does not prove that every input with nonzero projection contributes.

Section 4 constructs a single signed average of value $1/80$ for which preserving the average by projecting the first corrected input requires the whole extension by $\mathbb Z_3$. This is for a **fixed choice** of adelic lift and lattice. The original system also admits the zero lift with no enlargement.

## Descent and a one-input bound for arbitrary actions

The [new draft](stationary-descent.pdf) and [source](stationary-descent.tex) propose three different conclusions. The companion notes below supply two inputs. The general case also depends on the canonical quadratic model in [Theorems 84.1](sections/universal-power.tex) and [101.1](sections/ordinary-characteristic.tex), the [alignment theorem](sections/partial-division.tex) and the [tensor contraction in Theorem 114.2](sections/scalar-infinite.tex). These dependencies matter for checking the claim.

* **Theorem 7.1 on page 18** gives an exact test for one function against all bounded partners, for the signed scalar average and for scalar mean square. Project the density in (16) to the two opposite states. For mean square retain the limiting sample measure as a parameter. For the signed average integrate it out first. The two seminorms at the end of §7 have exactly the respective null spaces. They require limiting phase laws.
* **Theorems 1.1 and 7.1** give a structural criterion for an invariant family of normalized phase orbits to contribute. The translation must come, up to a change of coordinates and a compact error, from an adelic square cocycle on the pretentious factor with the equivariance and joint return of (8)–(9). A signed test exists at each prescribed rational frequency, with the three profiles allowed to vary. The restriction to an invariant family matters.
* **Theorem 8.1 on page 20** gives a structural upper bound on an individual function. After the correction (17) write $G_i$ for its coefficient on a compact extension over the pretentious factor $W$. Let $\Pi$ be spectral projection onto the pretentious characters on the relative square of this extension over $W$. For $|f_i|\le1$ the proposed bound is

$$
 \limsup_N\mathbb E_N |C_{m,n}(f)|^2
 \le \min_i\int_W
   \|\Pi_w(G_{i,w}\otimes\overline{G_{i,w}})\|_{\mathrm{op}}\,d\beta_W(w).
$$

Here $\Pi_w$ acts on Hilbert–Schmidt operators on a conditional fibre. A scalar correlation of root mean square $\delta$ forces a finite-dimensional projection with integrated squared mass divided by its rank at least $\delta^2$ in each position. The converse for this structural bound is open. Neither these tests nor the earlier conditional inverse theorem assert convergence.

The new step in the proof is to compare independent copies above a spectral factor. Four points give one uniform compact error across all times, even with infinitely many prime heights. Conditioning on the base, then squaring the corrected product, eliminates the remaining adelic translation from the upper bound.

## Moving Fourier labels and a conditional square

The [short note](moving-labels.pdf) gives Theorem 5.1 and Corollary 5.2 for the affine actions

$$
  T_q(b,x)=(T_q b,q^2 R_q(b)^*x+\beta_q(b))
$$

on a probability base with a Haar fibre dual to a countable rational vector space $V$. It assumes the action $(b,v)\mapsto (T_q b,R_q(b)^{-1}v)$ on the label bundle with counting measure over the base has spectrum on countably many cosets of the pretentious characters. There is no restriction on the number of prime heights. The proof uses no earlier chapters.

The test carries one label to both leg positions and records a translation phase $z$ on the solenoid. For each subsequential law of the sample measures, draw two phases $z,z'$ independently given the same three states and limiting sample measure. Equation (19) integrates the squared modulus of the input Fourier coefficient against $e_1(z-z')$ and takes a supremum over laws. The resulting seminorm controls scalar mean square. In either leg it vanishes precisely when every pair of partners gives cancellation. For signed averages one can condition just on the three states, obtaining an upper bound. The circle example on page 13 gives seminorm one with signed vanishing against every pair of partners. Conditioning only on the opposite two states retains this cancellation. The last paragraph gives an exact operator test in all six problems and a least factor generated by the orthogonal complement of its kernel.

The least rational Fourier factor in all three slots and for both averages uses the labels where the two draws agree with positive probability modulo the subgroup in equation (7), followed by rational span. For the finer individual factors the actual first Fourier coefficient matters. The result classifies contributing labels by limiting conditional laws. The following companion addresses the structure of the translations.

## Which translations contribute

Take $s=2mn/(m^2+n^2)$ and $t=(m^2-n^2)/(m^2+n^2)$. On the normalized label bundle, or on any standard measure-preserving space $(Y,\beta)$ of $\sigma$-finite measure with the same spectral hypothesis, consider a solenoid-valued cocycle $Z_{qr}=q^2 Z_r+Z_q\circ T_r$. The [31-page paper](adelic-lift.pdf) and its [source](adelic-lift.tex) propose the following criterion in Theorem 1.1 and Corollary 10.3.

For some $r\in\mathbb Q^\times$ and bounded square-integrable $F_i$ the correlation

$$
 I_{s,t,r}=\int e_r(Z_s+Z_t) F_1(T_su) F_2(T_tu) F_3(u)\,d\beta(u)
$$

has positive upper mean square if and only if the following two conditions hold on an invariant part.

1. After a change of coordinates the cocycle lifts to an adelic square cocycle $W$. The lifted shifts of the base by a positive real and a tuple of prime units act on $W$ by square dilation up to coboundaries and errors in one transported family of compact subgroups. Equations (2) and (27) specify this condition, including the case of infinitely many primes with heights.
2. For some finite-measure set $E$ and compact adelic set $C$, the average measure of $\{u\in E:T_su,T_tu\in E,\ W_s(u)+W_t(u)\in C\}$ has positive limsup.

The same criterion gives nonvanishing of the signed scalar average for some choice of frequency and inputs. For a prescribed frequency one needs the Fourier coefficient of the conditional law in §9. Neither test asserts convergence of the original average.

The proof compares two sampled slopes to obtain an identity in a quotient of cocycles. Sections 4–5 turn the identity into an additive map on the adeles. Sections 6–8 lift it to a single cocycle. Section 9 shows that displacements escaping every compact set contribute Haar measure in the limiting phase. Section 10 handles countably many cosets by adding a compact group to the action and proving that its elements fix the contributing cocycle class.

## Direct bounds for the scalar integral

[Theorem 117.1](sections/scalar-return.tex) proposes an inverse bound with **no tower in the definition of the test**. Write $A=\mathcal P(X)$ for the factor with spectral measure supported on the pretentious characters and $H=\mathcal H(X)$ for the factor allowing countably many cosets of those characters. For $|f_i|\le1$ put

$$
 I_{m,n}=\int T_{2mn}f_1\,T_{m^2-n^2}f_2\,T_{m^2+n^2}f_3\,d\mu,
 \qquad
 \delta_A=\limsup_N|\mathbb E_{m,n}I_{m,n}|,\quad
 \delta_H=\limsup_N(\mathbb E_{m,n}|I_{m,n}|^2)^{1/2}.
$$

Use the uniform triangle $1\le n<m\le N$. For $F=A$ or $H$, write $u$ for the factor point, $\mu_u$ for the law of $x$ given $u$, and $\xi$ for the law of $u$. Form $X\times_F X$ by drawing $x,x'$ independently from $\mu_u$. A test consists of a probability distribution $\kappa(x,x')$ on $L=\widehat{\mathbb Q}$ for each such pair. It must meet two conditions.

1. For every positive-measure set $E$ in $F$, there is a fixed positive rational $q$ such that, with $d=2mn/(q(m^2+n^2))$, a positive upper proportion of samples $(m,n,u)$ have $u,T_du\in E$ and
   $$
       \kappa(T_dx,T_dx')=(d^2)_*\kappa(x,x')
   $$
   for almost every pair over $u$. Here $d^2$ acts on $L$ by duality with multiplication by $d^2$ on $\mathbb Q$.
2. The kernel $k(x,x')=\int e_1\,d\kappa(x,x')$ is positive semidefinite on almost every fibre, where $e_1$ is evaluation at $1$.

For **each** input $f=f_i$ there is such a test with

$$
 \int\!\!\iint f(x)\overline{f(x')k(x,x')}\,
       d\mu_u(x)d\mu_u(x')d\xi(u)\ \ge\ \delta_F^6 .
$$

Taking the square root of the supremum gives $\|f\|_{\mathrm{ret},F}\ge\delta_F^3$. Equivalently a small seminorm in one slot bounds the scalar correlation for every pair of bounded partners. The factor generated over $F$ by the ranges of these kernels suffices in every position. The bound is one-sided. [Proposition 119.1](sections/scalar-example.tex) gives a **maximal seminorm with zero scalar mean square** against every pair of partners, including when $A=H$. The equivalence below concerns conditional mean square over the stationary base.

The proof first [groups the quadratic orbits over the pretentious factor](sections/scalar-orbits.tex). In a scalar limit, the stationary coordinate at one vertex and the opposite two states are independent over the spectral coordinate, by [Theorem 115.1](sections/scalar-tower.tex). One can therefore compare a phase at $x$ with a sample of that phase conditioned on the stationary coordinate and the opposite pair. The common translation disappears in their difference. Repeat at $x'$ using the **same** opposite pair, then average over that pair. This gives positivity, exact dilation on returns and the quantitative lower bound.

## The conditional question

Let $T$ be a probability-preserving action of $D=\mathbb Q_{>0}^{\times}$ on a standard probability space $X$. Put $T_q f=f\circ T_q$. For an action of the positive integers one can first take its invertible extension. Average uniformly over $1\le n<m\le N$, writing

$$
 P_1=2mn,\qquad P_2=m^2-n^2,\qquad P_3=m^2+n^2,\qquad
 r=P_1/P_2,\qquad s=P_1/P_3 .
$$

The common dilation $k$ drops out of the scalar integral by invariance. Using the full square with an absolute value on the difference of squares gives the same average off the diagonal.

Given a factor $B$, write $\beta$ for its law and $\mu_b$ for the conditional law of $x$ over $b$. We test a single bounded function $f$ in any one of the three slots. The question is whether

$$
 \mathbb E_{m,n}\left\|\mathbb E\left(
            \prod_i T_{P_i}f_i\;\middle|\; B\right)\right\|_2^2
 \longrightarrow 0
$$

for **every** pair of bounded partners. The proposed answer uses a single seminorm of $f$. The same seminorm works for all three slots. The assertion implies a sufficient factor for the ordinary scalar averages, including bounded parameter weights. It allows for cancellations when one integrates over $B$ or over the parameters. The signed scalar average can fail to converge. See [Section 25](sections/inverse.tex) for that issue.

## Step 1. Choose the base using the two legs

It suffices that for each pair of bounded functions $F,G$ with $\mathbb E(F\mid B)=0$,

$$
 \mathbb E_{m,n}\big\|\mathbb E(T_r F\cdot G\mid B)\big\|_2^2
 \longrightarrow 0 .
$$

[Lemma 102.1](sections/ordinary-all-labels.tex) gives the other pair estimates used in the proof. When this works with the trivial base, the conditional expectation in the original question is just the scalar integral.

There is always a canonical choice $B=\mathsf C(X\mid\mathbf 0)$ from [Section 7](sections/tower.tex). Starting with the trivial factor, adjoin bounded functions whose translates $T_r F$ can be approximated in mean square by bounded linear combinations of a fixed number of functions with coefficients on the current factor. The functions in the approximation can depend on $N$, the coefficients can also depend on $r$, and the number and bounds depend on the tolerance. Iterate, taking joins at limit stages. Separability gives stabilization at a countable stage. The stationary factor is the least factor satisfying the displayed condition.

## Step 2. Test one function using a leg and the hypotenuse

Let $L=\widehat{\mathbb Q}$, the compact group of homomorphisms from the additive rationals to the circle. A point $t$ has a value $e_a(t)$ at each rational $a$. The map $t\mapsto d^2t$ satisfies $e_a(d^2t)=e_{d^2a}(t)$.

Assign measurably to each $x$ a probability measure $\lambda_x$ on $L$. For $d\in D$, let $R_d$ consist of the base points $b$ for which there is a $z\in L$ with

$$
 \lambda_{T_d x}=(t\mapsto d^2t+z)_*\lambda_x
 \qquad\text{for }\mu_b\text{-almost every }x.
$$

Here $z$ may depend on $d$ and $b$. It is shared by the entire fibre. Keep the assignments with this return property. For **each** measurable $E\subset B$ of positive measure there is a fixed rational $q>0$ such that

$$
 \limsup_N\mathbb E_{m,n}
     \beta\big(E\cap T_{s/q}^{-1} E\cap R_{s/q}\big)>0 .
$$

The rational $q$ can depend on $E$ and is independent of $N,m,n$. With $h_\lambda(x)=\int e_1(t)\,d\lambda_x(t)$, set

$$
 \|f\|_{\rm ret}=\sup_\lambda
    \|\mathbb E(f\overline{h_\lambda}\mid B)\|_2 .
$$

The proposed [Theorems 103.2](sections/ordinary-square.tex) and [104.1](sections/ordinary-one.tex) assert that **vanishing against all partners in conditional mean square is equivalent to $\|f\|_{\rm ret}=0$**. The supremum is attained. One may restrict to assignments whose image at every rational frequency is finitely supported almost surely. The least sufficient factor over $B$ is generated by the $h_\lambda$.

For example, a genuine solenoid coordinate $t(T_d x)=d^2t(x)$ supplies the point mass at $t(x)$. Every $R_d$ is then the whole base. Allowing returns on portions of the base also captures transports that permute the labels being evaluated. [Section 46](sections/suspension.tex) gives an example where the all-times condition for finite sets would miss every nonconstant fibre character.

## Quantitative consequences

For $|f_i|\le1$ write

$$
 C_{m,n}=\mathbb E\left(\prod_i T_{P_i}f_i\;\middle|\;B\right),
 \qquad C^0_{m,n}=\prod_i T_{P_i}\mathbb E(f_i\mid B).
$$

The upper root mean square of $C_{m,n}$ is at most $\min_i\|f_i\|_{\rm ret}$. For $C_{m,n}-C^0_{m,n}$ the same bound holds with the inputs centred over $B$. In particular the result controls deviations in the scalar integral by Cauchy–Schwarz.

Suppose the latter excess has upper root mean square $\delta>0$. [Theorem 105.1](sections/ordinary-large-phase.tex) proposes three fixed phases $F_i$ on one extension $Y\mid U$ preserving the law of $x$ given $b$. Each passes the quadratic test in [Section 80](sections/power-criterion.tex). There are domains $E_i$ on the base $U$ where the phases are nonconstant and their conditional coefficients against $f_i$ are at least $\sqrt2\,\delta/3$ in modulus. With upper probability at least $\delta^4$ over the base point $u$ and the uniform triangle, **all three** $T_{P_i}u$ belong to their domains and the product $\prod_i T_{P_i}F_i$ is constant on the fibre at $u$. The three phases work along the same sequence of scales.

## How the proof fits together

| Step | Main input |
| --- | --- |
| Detect a triple of phases from a nonzero mean square | Mark the average by its conjugate. The operator argument in [Sections 8–9](sections/joinings.tex) and the [passage to actual equations](sections/actual.tex) supply a match at the sampled times. |
| Put both legs in a common group | [Sections 85](sections/ordinary-types.tex) and [87](sections/ordinary-type-return.tex) identify the lines that occur together. [Sections 94–96](sections/euler-marks.tex) transfer the isomorphisms between their groups to actual times. |
| Normalize the operators | [Sections 97–98](sections/ideal-centres.tex) use the operations that kill each label. Two copies with the same annihilator admit the same correction. [Sections 91–93](sections/centre-lift.tex) make the correction abelian modulo a finite central subgroup. |
| Exclude all three remainders | An independent triangle absorbs the movement of the hypotenuse in [Section 100](sections/type-alignment.tex). [Section 70](sections/defect-target.tex) allows the resulting target to vary with the scale. [Section 99](sections/ordinary-formal-N.tex) deals with torsion. |
| Return to the original space | [Theorem 101.1](sections/ordinary-characteristic.tex) gives the sufficient quadratic factor. [Sections 103–104](sections/ordinary-square.tex) distinguish the coefficients that actually contribute via their normalized returns. |

The claimed criterion pertains to conditional mean square. It does not assert that every nonzero seminorm produces a nonzero **signed** scalar limit, or that every set of positive multiplicative density contains a Pythagorean triple.

## What survives integration over the base?

Use the stationary factor $B$ from Step 1. [Theorem 115.1](sections/scalar-tower.tex) applies when **at least one** bounded input belongs to $B$. The other two inputs can be arbitrary. The special case of the tower of relatively compact extensions of the pretentious factor $\mathcal P$ is proved first in [Theorem 111.1 and Corollary 111.2](sections/scalar-distal.tex). This covers every input on a distal system.

- The signed average changes by $o(1)$ upon projecting all three tests onto $\mathcal P$.
- The mean square of the error **after integration over the state space** tends to zero upon projecting all three tests onto $\mathcal H$. This factor permits spectrum carried by countably many cosets of the pretentious characters.

For a bounded $f$ in $B$, vanishing in scalar mean square against all pairs of partners is equivalent to

$$
   \mathbb E_{m,n}\big|\langle T_{\rho_i}f,g\rangle\big|^2
                 \longrightarrow0\quad\text{for all }g\in L^2(X),
   \qquad (\rho_1,\rho_2,\rho_3)=(P_1/P_2,P_2/P_1,P_3/P_1).
$$

For either leg this says exactly that $f$ is orthogonal to $\mathcal H$. For the hypotenuse the last display in [Section 111](sections/scalar-distal.tex) gives a spectral test for the remaining drift. The full result allows the approximating functions in Step 1 to vary with the scale.

Here is the argument for relatively compact extensions. At a first failing stage of the tower, a conditional expectation defines a tensor of bounded Hilbert–Schmidt norm. Tracing out two entries gives compact operators on the opposite spaces. Their spectral projections reduce all the inputs to finite-dimensional modules over $\mathcal P$. A surviving tensor would give nonzero contractions on a [bipartite graph](sections/scalar-graphs.tex) with one edge cut open. [Sections 107](sections/scalar-local.tex) and [108](sections/scalar-coupling.tex) put local Pythagorean triples at the vertices, with every slope inside a prescribed positive-measure set. The ratio at the two free ends then varies sufficiently to invoke the spectral criterion of [Section 109](sections/scalar-shifts.tex). The [tensor argument](sections/scalar-tensors.tex) explains how the two extra unitary matrices can be moved to the free end. This forces the first leg into a single coset, contradicting the initial reduction.

For the general step in the tower, [Section 112](sections/scalar-kernels.tex) identifies the closed span of the relevant functions with the ranges of pretentious Hilbert–Schmidt kernels on a relative square. Over $\mathcal P$ the kernels give a decomposition into finite-dimensional spaces which can be permuted by the action. The key bound is elementary. For each family of equivalent orthogonal minimal projections of rank $m$, the diagonals of the matrix units give mutually orthogonal nonzero vectors in $\mathbb C^m$. There are at most $m$ such projections. The labels of the resulting blocks carry a pretentious action with counting measure. [Section 113](sections/scalar-labels.tex) handles the possibility that a spectral coset varies with the ergodic component, and [Section 114](sections/scalar-infinite.tex) extends the tensor argument to these labels.

### When all three inputs are arbitrary

Write $D_B f=\mathbb E(f\mid Z_{\rm ret})-\mathbb E(f\mid B)$ with $Z_{\rm ret}$ the least sufficient factor from Step 2. Use $I_{m,n}(f)$ for the scalar integral, $\Lambda_N(f)$ for its average, and apply projections to all three inputs. [Corollary 115.2](sections/scalar-tower.tex) gives

$$
   \Lambda_N(f)=\Lambda_N(f_{\mathcal P})+\Lambda_N(D_B f)+o(1),
$$

$$
   \mathbb E_{m,n}|I_{m,n}(f)-I_{m,n}(f_{\mathcal H})-I_{m,n}(D_B f)|^2
        \longrightarrow0 .
$$

For $|f_i|\le1$ the upper absolute signed error after removing the $\mathcal P$ term, and the upper root mean square after removing the $\mathcal H$ term, are each bounded by $\min_i\|f_i-\mathbb E(f_i\mid B)\|_{\rm ret}$. The remaining issue for a scalar inverse criterion is to decide when the matched phases in the second term cancel upon integration over $B$.

## A concrete obstruction to the scalar converse

Let the base $B$ be the product of one copy of the additive $2$-adic integers per prime, with time $q$ adding $v_p(q)$ in coordinate $p$. It is ergodic with $B=\mathcal P(B)$. Consider a system on $B\times L$,

$$
 T_q(b,x)=(T_qb,q^2 x+Z_q(b)),\qquad
 Z_{qr}(b)=q^2 Z_r(b)+Z_q(T_r b).
$$

For $f(b,x)=e_1(x)$ the difference $x-x'$ on the relative square over $B$ always transforms by $q^2$. The point mass there gives $\|f\|_{\mathrm{ret},B}=1$. The triple $f,f,\bar f$ has conditional correlation of modulus one at every sample. But after integration in $b$ the phases $e_1(Z_s+Z_t)$ can cancel, where $s=P_1/P_3$ and $t=P_2/P_3$.

[Theorem 118.1](sections/scalar-affine.tex) shows for this base and a larger class that a frequency contributing to scalar mean square must have a measurable transfer, which in this example means
$$
                    Z_q(b)=Y(T_q b)-q^2Y(b).
$$
A surviving coefficient gives a transfer on a limiting joining. Two changes of a single prime coordinate, at distinct primes, then give a transfer on the original base by subtraction. For mean square one first records the conjugate scalar integral as an invariant mark. [Lemma 118.2](sections/scalar-affine.tex) removes that mark by uniqueness of the atom on a relative square.

[Proposition 119.1](sections/scalar-example.tex) constructs a cocycle without a transfer, even in the closure of those admitting one. Every scalar mean square with $f$ in one slot and arbitrary bounded partners then vanishes. [Proposition 119.2](sections/scalar-example.tex) extends the construction to prescribe the rational subspace of frequencies admitting transfers on every essentially free ergodic stationary base. The scalar criterion itself retains the spectral hypotheses of Theorem 118.1.

## An exact local inverse theorem

There is a second class where measurably removing the translation is too strong. [Theorem 121.1](sections/scalar-local-converse.tex) proposes a criterion for arbitrary measurable translations over **locally parametrized bases**. Choose finitely many real or $p$-adic places. Let $H$ be the product of the corresponding fields and let $G$ be the product of their nonzero square subgroups. Write $\tau(q)$ for the diagonal element $q^2$ of $G$. Suppose $T_q$ on the ergodic base is the restriction of a strongly continuous action $R$ of $G$ along $\tau$.

A Fourier label $v$ survives exactly when there is a measurable $Y_v:B\to L$ for which

$$
  \tau(q)\longmapsto Z^v_q-Y_v\circ T_q+q^2Y_v
$$

extends continuously to $G$ in the topology of convergence in probability. Here $Z^v_q$ is the translation restricted to the rational line through $v$. The labels form a rational subspace. In each of the three positions the scalar mean square vanishes against all partners precisely when all the corresponding Fourier coefficients of the input are zero, including the zero coefficient. For a free action of $G$ the same test works for the ordinary signed average. Both limits exist in this class.

Three facts give the criterion.

1. A surviving matched triple gives an identity on a positive-measure set of $a$ in $H$. With $[Z]$ the class of a scalar translation modulo measurable changes of coordinates, it reads
   $$
       R_a^*[Z]+R_{1-a}^*[Z]=[Z].
   $$
   Compare four nearby pairs with the same sums to show that $a\mapsto R_a^*[Z]$ has locally constant increments for each small step. This extends it to an additive map on $H$. No topology on the quotient by coboundaries enters this step.
2. The defect of additivity of a measurable representative is a symmetric cocycle. Splitting this cocycle via [Pontryagin duality](https://guests.mpim-bonn.mpg.de/dobbendebruyn/doc/LCA.pdf#page=3) gives a continuous additive lift. Its defect of equivariance gives the continuous translations in the criterion.
3. For a free base, any two of the three limiting points $R_a u,R_{1-a}u,u$ determine the remaining point and the parameter. With continuous translations the remaining phase is determined too. Suitable bounded partners detect every surviving coefficient.

[Proposition 120.3](sections/scalar-places.tex) gives an example for every prime $p$. A Bernoulli shift controls the valuation, and the square units rotate the second base coordinate. The translation uses independent Haar variables on $p$-adic balls of random radii. Its sums escape every fixed ball, which prevents a transfer. Every coefficient nevertheless survives, even for the signed average.

The local theorem uses an affine action with a fixed rational space of labels and a base parametrized by finitely many places. The general return factor permits moving labels and does not impose this local form on the base.

## Only the pretentious factor needs local parameters

[Theorem 122.1](sections/scalar-local-stationary.tex) relaxes the base hypothesis. Let $B$ be ergodic and stationary in the sense of Step 1. Suppose only the action on $A=\mathcal P(B)$ is parametrized by the local group $G$ above. The action on $B$ need not have such a parametrization. Keep the affine extension with arbitrary measurable translations on $B$.

Let $V_A$ be the Fourier labels whose translations can be changed by a measurable transfer **on $B$** to a continuous family in probability **on $A$**. Make the corrections for a basis simultaneously. The least sufficient factor for scalar mean square in each position is

$$
                \mathcal H(B)\vee\widehat{V_A}.
$$

For the signed average $A\vee\widehat{V_A}$ suffices. It is least sufficient if the local action on $A$ is free. Both the signed average and the scalar mean square converge. These statements concern the ordinary uniform triangle.

The key descent uses the [invariant-tensor theorem](sections/scalar-tensors.tex). A nonzero matched term gives a transfer on a positive invariant domain of a limiting triple. The domain can see the first leg only through $\mathcal H(B)$. Comparing two independent copies of that leg over $\mathcal H(B)$ gives a transfer for the difference of their translations. On the relative cube this difference is additive, so the original translation descends to $\mathcal H(B)$ after a change of coordinates.

The closure of rational times on this larger factor, recorded together with their local parameters, covers $G$ with compact kernel. The kernel acts by scalars on the different spectral cosets. A positive-measure relation among the translations implies that the stabilizer of their class in this kernel has finite index. The four-slope argument on the resulting finite cover forces the entire kernel to fix the class, giving descent to $A$. The same descent applies to mean square by Lemma 118.2.

[Theorem 123.1](sections/local-signed.tex) also treats the signed test in the presence of a kernel in the local action on $A$. It tests the remaining coefficient using the spectral measure for a unitary action twisted by its translation. The multiplier is the norm of a conditional character average of the local parameters. This describes possible further cancellation after projecting to the signed factor. For the unrestricted triangle, [Theorem 123.2](sections/local-signed.tex) locates any zero at a dyadic character of conductor 16 with finite order at 2. In the four-point example the signed test keeps only the constant and order-two modes, while the mean-square test detects all four.

[Proposition 121.6](sections/scalar-local-converse.tex) gives a separate test for when a surviving translation can be removed entirely. After decomposing it into local fields, test tightness at powers of one contracting time in each field. For the random-ball construction, this occurs exactly when the mean of the integer exponent of the ball radius is finite.

## A finite extension without restrictions on the pretentious factor

[Theorem 124.1](sections/scalar-finite-base.tex) applies to the same affine model over every ergodic stationary base $B$. It has **no local hypothesis**. If a matched frequency contributes in scalar mean square, its translation is cohomologous to one on a finite extension of $\mathcal P(B)$ inside $\mathcal H(B)$. In these corrected coordinates one can project the base coefficients to $\mathcal H(B)$ in scalar mean square. This gives a sufficient factor. It does not give a converse.

The proof works with the original, unmarked stationary triple and full local slope. Every invariant function of these points depends only on the three $\mathcal H(B)$ coordinates and the slope. This follows from the invariant-tensor theorem over an ergodic component of the drift joining. For an extra invariant mark, [Lemma 118.2](sections/scalar-affine.tex) shows that the conditional distribution of the solenoid displacement is a mixture of Haar measure and a single atom whose location is independent of the mark. Only the mass of the atom can vary. A positive-mass domain can be compared with its translates by all sufficiently small coset rotations of the first leg. Thus the stabilizer of the translation class is open in the compact rotation group and has finite index.

## Descent to the pretentious factor on all stationary bases

[Theorem 126.1](sections/scalar-kernel-descent.tex) strengthens the preceding necessary condition. For arbitrary ergodic stationary $B$, each contributing translation in the affine model is cohomologous to a cocycle on $\mathcal P(B)$ itself. This concerns the translation. The base coefficient in scalar mean square may still see $\mathcal H(B)$. There is no assumption that the base action factors through finitely many local fields.

The proof subtracts the average over the finite rotation group of the extension in Theorem 124.1. On the remaining part the slope identity gives additive increments at each local place. Their equivariance under products of leg ratios would force a nontrivial spectral coset to be pretentious by [Theorem 74.4](sections/euler-lifts.tex). Hence the increments vanish.

The delicate step is treating all prime units together. The quotient of cocycles by coboundaries can have poor separation properties. Invariance under every finite change alone would leave a gap. [Theorem 125.1](sections/scalar-product-additive.tex) extracts an additive map on an entire product of $p$-adic integer rings, by comparing independent samples after four transitions in a coupling. The exceptional primes of a typical slope have finite reciprocal sum. First test each fixed subset of that kind and then the entire product. This gives simultaneous unit invariance. Bessel's inequality on valuation-one events supplies two distinct primes whose ratio acts trivially after a power, whereas its action on the class is by the square of the ratio. This removes the remaining obstruction.

An independent [graph argument](research-record/2026-12-30/verification/88-torsion-reduction.tex) for the same descent uses [rational multipliers](research-record/2026-12-30/verification/89-torsion-multipliers.tex), [a coupling](research-record/2026-12-30/verification/90-torsion-coupling.tex) and [cancellation at eight vertices](research-record/2026-12-30/verification/91-torsion-conclusion.tex). Both arguments are research drafts.

## An adelic cocycle for each surviving translation

[Theorem 127.1](sections/scalar-adeles.tex) keeps the increments from the preceding proof. Write $\mathbb A$ for the adeles of $\mathbb Q$ and $\mathbb I$ for the ideles with positive real component. An adele has a real component and a $p$-adic component at every prime, integral outside a finite set. An idele has unit components outside a finite set. The solenoid $L$ is $\mathbb A/\mathbb Q$, with quotient map $\pi$ as in [Conrad, Theorem 3.2](https://kconrad.math.uconn.edu/blurbs/gradnumthy/characterQ.pdf#page=7).

Each contributing translation is cohomologous to $\pi(W_q)$, where $W$ is a continuous cocycle in probability on $\mathbb I$ with values in the adeles over the pretentious factor. At rational times it obeys the same square-dilation rule as the original cocycle. There is an additional spectral restriction. For every set $J$ of places with finite reciprocal prime sum, the action on the base and the $J$ components of the adeles by $y\mapsto q^2y+(W_q)_J$ has pretentious spectrum in its unitary representation on the space with Haar measure.

The proof first assembles the additive derivatives on two overlapping products and the finitely many missing places. A typical slope ratio is an idele on any fixed $J$ as above. The equivariance of the derivative on that subset extends to almost every Euler parameter by nonsingular ergodicity. To treat one prescribed idele, express it as the difference of two sums of three ratios with rational corrections. Outside a set with finite reciprocal sum all six ratios are units. On the exceptional set use the result already proved for every such set. This permits a single continuous additive lift over the adeles.


## Exactly which affine labels contribute

[Theorem 128.1](sections/scalar-escape.tex) proposes a necessary and sufficient condition for the occurrence of a **single fixed Fourier label** in the affine model over an arbitrary ergodic stationary base $B$. It applies on the ordinary triangle and on fixed grids and sectors of positive asymptotic density. Use a fixed choice of sampling throughout.

1. The translation in that label must be cohomologous on $B$ to $\pi(W_q)$ on $A=\mathcal P(B)$, with $W$ a continuous adelic cocycle in probability as in [Section 127](sections/scalar-adeles.tex).
2. Set $s=P_1/P_3$, $t=P_2/P_3$ and sample $u$ from the law of $A$ independently of $m,n$. For some fixed compact set $K$ in the adeles one must have
   $$
     \limsup_N\Pr_{m,n,u}\big(W_s(u)+W_t(u)\in K\big)>0.
   $$

Both conditions together are equivalent to the existence of bounded coefficients in the three matched modes with nonvanishing scalar mean square. They are also equivalent to the existence of coefficients with a nonvanishing signed average, using an upper limit in absolute value. Different choices of $W$ give the same answer. Their displacements differ by a sum of three terms with fixed marginal laws.

For the proof, average over small common real and prime-unit shifts of the base. Their effect on the displacement $y=W_s+W_t$ is multiplication by $a^2$ up to a uniformly small error in probability. The resulting transform of the phase tends to zero as $y$ escapes every compact set, by a real integral and local quadratic sums. Use the one-point compactification of the adeles in the limiting distribution. On the part that stays finite, $y$ is a function of the three base points. Two conditionally independent copies would differ by a variable whose law is invariant by every square dilation. Each coordinate has a contracting rational dilation, so this difference is zero. Positive mass on this graph can be detected by fixed products of bounded functions on the three states.

Let $\mathcal V_*$ be the set of labels passing the test. In either leg, an individual input gives vanishing scalar mean square against **every** pair of partners if and only if all its corrected coefficients in $\mathcal V_*$ have zero projection to $\mathcal H(B)$. The least sufficient factor for either leg is therefore
$$
   \mathcal H(B)\vee\widehat{\operatorname{span}_{\mathbb Q}\mathcal V_*}.
$$
The proof uses the fact that, in almost every limiting law obtained by retaining the sample, each of the two leg states on $\mathcal H(B)$ determines the other. The rational span appears when generating a factor. We have not assumed the set of labels passing the test is closed under addition. [Corollary 128.2](sections/scalar-escape.tex) gives the separate cancellation tests for the hypotenuse and for individual inputs in the signed problem. The general scalar question with arbitrary moving labels remains open in this account.


## A prime sum when the places act separately

[Theorem 129.1](sections/scalar-separated.tex) evaluates the compact mass test when each output coordinate of $W$ depends on the idele only through the same place. Write $\epsilon_p$ for the probability that the $p$-coordinate of the translation at $p$ is nonintegral. The label occurs exactly when $\sum_p\epsilon_p/p$ converges. This follows by estimating the probability that $p$ divides one of the three quadratic forms and using the independence of the local fields of random variables implied by the cocycle law and ergodicity.

[Proposition 129.2](sections/scalar-separated.tex) gives two examples over products of local Bernoulli shifts.

- With $\epsilon_p=1/p$ every input can be detected even in the signed average. There is a transfer separately at each prime, and there is no global transfer in any nonzero label.
- With $\epsilon_p=1$ every sparse representation in Theorem 127.1 has pretentious spectrum and the translation already has a continuous adelic lift, yet every nonzero label disappears in scalar mean square.

## Moving labels in finite invariant families

[Theorem 130.1 and Corollary 130.3](sections/moving-finite.tex) allow the normalised Fourier labels to move by a measurable rational linear cocycle over the base. On each invariant family with finite fibres, the base point together with the label forms a finite cover. After splitting into ergodic pieces, apply the one-label test above to the translation evaluated on that cover. One can isolate each piece by choosing the two partners with the corresponding frequencies. This treats countably many finite families without a finite-rank assumption. Under the stated tightness assumption the part carried by finite families separates from the other labels even if those labels are present.

[Theorem 131.1](sections/moving-local.tex) gives convergence and least sufficient factors for mean square in all three positions on the finite-family part when the pretentious factor of the original base has finitely many local parameters. A finite cover can gain extra spectral characters on infinitely many sparse primes. The proof uses the adelic lift to eliminate the extra coordinates of the translation before applying local detection.


## Infinite moving families without heights

[Theorem 134.2](sections/sigma-joining.tex) treats the action
$$
       (b,x)\mapsto (T_qb,q^2 R_q(b)^*x+\beta_q(b))
$$
on the product of a probability space and the dual of a countable rational vector space $V$. It allows arbitrary measurable translations giving an action. Here are its two hypotheses.

- After removing both the square dilation and the translation, the action $(b,x)\mapsto(T_qb,R_q(b)^*x)$ has pretentious spectrum.
- The counting space of pairs $j=(b,v)$, $v\in V$, with action $S_q j=(T_q b,R_q(b)^{-1}v)$, has no height. On any invariant part of positive measure this excludes a measurable function that increases by $\log q$ at time $q$, or by $v_p(q)$ for a fixed prime $p$.

Evaluate the translation at the transported label, obtaining the solenoid cocycle $Z_q(j)$. On the largest invariant part admitting an adelic lift after correction, use $W_s(j)+W_t(j)$ as before. In either leg a coefficient is detectable in scalar mean square exactly when the following integral has positive upper limit for some set $E$ of finite counting measure over the base and some compact set $K$ in the adeles.

$$
 \mathbb E_N \int_{\{j,S_sj,S_tj\in E,\ W_s(j)+W_t(j)\in K\}}
                      |\widehat f(j_i)|^2\,d\tau(j),
           \qquad j_1=S_sj,\quad j_2=S_tj .
$$

Here $\tau$ denotes counting measure over the base probability. This tests the **joint** return of the three states and the displacement at the original scales. It gives a least sufficient factor in either leg even for infinite families. For the proof, [Section 132](sections/sigma-heights.tex) identifies the homogeneous distributions on the solenoid, [Section 133](sections/sigma-adeles.tex) treats an ergodic base of infinite measure, and [Section 134](sections/sigma-joining.tex) assembles the measurable corrections before testing the original sequence.

[Proposition 135.1](sections/sigma-examples.tex) uses a recurrent random walk for the normalized labels. No nonzero label belongs to a finite invariant family, yet with zero translation the ordinary signed limit detects every nonzero input in each position. [Proposition 135.2](sections/sigma-examples.tex) gives a different example in which a common drift can prevent the three labels from returning together, even with zero translation.


## One least factor on a real flow

In [Sections 136](sections/real-bridge.tex), [137](sections/real-orbits.tex) and [138](sections/real-factor.tex) the normalized action on pairs of base points and labels has spectrum carried by $q\mapsto q^{it}$. The counting space may now have a real height. Its action extends to a real flow $P_u$.

On the path through $j$ look for a measurable change of coordinates after which
$$
 Z_q(P_u j)=\iota_\infty(e^{2u}q^2g_j(q)).
$$
Here $g_j$ is a real additive homomorphism on the positive rationals, normalized by $g_j(2)=0$. Outside the paths admitting this description every label cancels. On the remaining paths use the displacement
$$
       s^2g_j(s)+t^2g_j(t).
$$
Keep the part on which this displacement has positive upper probability of staying in a compact interval, in the sense of the integrated test in [Section 138](sections/real-factor.tex). Adjoin to the base the characters in the rational span of the retained labels at each base point. This gives the same least sufficient factor in **all three positions** for both the signed average and the scalar mean square.

The key distinction is between generating a factor and detecting a particular input. Dividing a label by large integers sends the tested real frequency to zero, so finite displacement mass suffices for generating the factor. At a particular label the Fourier transform of that mass can vanish. [Section 137](sections/real-orbits.tex) gives individual tests. In finite rank the scalar mean-square test only needs finite displacement mass, since a subsequence can be chosen with pointwise limits in the one-point compactification for all linear combinations of a fixed finite list of displacements. The signed test keeps a conditional average given the slope.


## A single prime height

Suppose that after removing the square dilation and translation the action on the counting space extends continuously to $\mathbb Q_p^\times$. It may have infinite label families and noncompact valuation shifts. [Theorem 139.1](sections/prime-bridge.tex) examines the translation on one path through the counting space. Put $q^\circ=q p^{-v_p(q)}$, and similarly for the path coordinate $x\in\mathbb Q_p^\times$. After a measurable change of compact coordinate the only candidate for survival is
$$
 \iota_p\big(x^2q^2(g(q^\circ)+B_{q^\circ}(x^\circ))\big),
$$
where $g$ is an additive homomorphism on the rational units and $B$ is a uniformly bounded additive cocycle on the unit group. In this formula $g$ is unique up to a bounded homomorphism. The proof takes an additive derivative on a ball, lifts it through a quotient with a discrete kernel and uses a single power of $p$ to handle the obstruction to lifting.

[Theorem 140.1](sections/prime-level.tex) determines exactly how bounded the residual must be at a given frequency. When the two leg ratios have valuations $a,b$, the unit-slice phase needs a representation with every value of $B$ in $p^{-2\min(a,b)}\mathbb Z_p$. Otherwise the phase cancels at almost every local slope on this chart. Existence of that representation is forced by an eigenfunction of a twisted unit action. Once it exists, the residual disappears and only the homomorphism displacement $s^2g(s^\circ)+t^2g(t^\circ)$ remains after the change of coordinates.

[Theorem 141.2](sections/prime-orbits.tex) gives individual tests, and [Theorem 142.1](sections/prime-factor.tex) describes the least sufficient factor in each position for scalar mean square. The groups of fibre characters of these factors are modules over $\mathbb Z_{(p)}$, so one can divide by every integer prime to $p$. Their rational spans agree and have an exact compact mass test. In [Proposition 143.1](sections/prime-example.tex) the actual label group is precisely $\mathbb Z_{(3)}$ inside $\mathbb Q$ in all three positions, even for the signed problem on the full triangle. The example has zero homomorphism displacement. Thus compact return alone would give a strictly larger factor here.


## General pretentious spectrum allowing a real height

[Theorem 148.1](sections/real-adelic.tex) and [Theorems 149.1–149.2](sections/real-return.tex) remove the real-height exclusion from the joint return problem in Section 134. The normalized action on the counting space must have pretentious spectrum, and on no invariant part of positive measure may a function increase by $v_p(q)$ at rational time $q$ for a fixed prime $p$. A function increasing by $\log q$ is now allowed.

The translation at the transported label must, after a change of coordinates, be the projection of an adelic cocycle $W_q$. If $S_a$ denotes the spectral action of an idele $a$, the additional requirement is that $W_q\circ S_a-a^2 W_q$ be a coboundary for each fixed $a$. The transfer is unique up to a homogeneous real function. Passing to the quotient by these functions gives the continuity near the identity needed to detect escape.

There is a nonzero scalar mean square for some tests exactly when the three states return together to a fixed set of finite measure and the displacement $W_s+W_t$ stays in a fixed compact set with positive upper mass. This is equivalent to some nonzero signed test. In the converse the three points determine all prime coordinates of the displacement on the finite part. A common real shift can reduce the real frequency to zero in the limit. The proof uses different partner tests at different real shifts.

The least sufficient mean-square factor in either leg is generated over the base by the rational spans of the labels with joint compact return. Individual vanishing can require a Fourier coefficient of a conditional distribution. The hypotenuse can require a smaller factor if a common drift separates the two legs from it. The mixing example at the end of Section 149 has full least factors in the legs and the trivial factor in the third position.

[Sections 144](sections/unit-bridge.tex), [145](sections/unit-compact.tex), [146](sections/unit-moving.tex) and [147](sections/unit-specialization.tex) give more concrete formulas when the normalized action is generated by a real flow, prime units and compact valuation rotations. In that case all three positions have the same least sufficient mean-square factor. When there are only real powers and unit characters, the prime-coordinate condition reduces to convergence of a reciprocal prime sum. The signed factor can already be smaller on the two units modulo three.


## Finitely many prime heights per ergodic component

[Theorem 153.1](sections/height-factors.tex) allows the full pretentious spectrum on the normalized counting space, assuming that on almost every ergodic component only finitely many primes have a height. The finite sets $F$ may vary with the component, with no common bound on their sizes. Real heights are allowed.

For a height $h_p$ choose an integer-valued version, so $h_p(T_qu)=h_p(u)+v_p(q)$. Use the lattice $K_u$ with coordinates $p^{2h_p(u)}\mathbb Z_p$ for $p\in F$ and zero elsewhere. It is transported exactly by the multiplier $q^2$. This is important because the height can be unbounded on the counting space.

- [Theorem 150.1](sections/height-lattice.tex) and [the lifting argument](sections/height-lift.tex) show that a surviving translation must come from an adelic cocycle after a change of coordinates. The discrepancy under a fixed idele shift is a coboundary up to errors bounded in a fixed enlargement of the lattice at the arrival state. The proof corrects additivity by taking the majority value of an increment, then uses measurable cohomology to lift after one fixed multiplier.
- [Theorem 152.1](sections/height-escape.tex) proves that even these errors cannot hide a displacement escaping to infinity. On each set with bounded heights, smoothing works first at frequencies sufficiently divisible at the primes of $F$. A conditional difference argument then gives Haar measure at infinity, so every nonzero frequency cancels there.
- In either leg the exact test for a given coefficient uses the conditional Fourier transform on the part that stays finite. Generate a group over $\mathbb Z_{(F)}$ from the surviving labels on each list $F$ and take their sum. This gives the least sufficient mean-square factor over the base. When only the rational span is needed one can replace the Fourier test by the joint compact-return test. The example at 3 explains why this last simplification can enlarge the factor.

The condition concerns the height primes on the normalized counting space. It does not follow from finiteness of the probability measure on the original affine system.
