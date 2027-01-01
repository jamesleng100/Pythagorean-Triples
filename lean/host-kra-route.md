# From additive higher characters to multiplicative structure

[FrantzikinakisHost.lean](Pythagorean/FrantzikinakisHost.lean) gives the main statements in the namespace `Pythagorean.Cube.FH`. The single external mathematical hypothesis is [Scale.Inverse](Pythagorean/HKInverse.lean), a rank-one inverse theorem on limits of **additive prime cycles**. It is a parameter of the theorems. The work here leaves the inverse theorem itself open in Lean. The [weighted inverse theorem in the partition-regularity manuscript](../partition-simple.tex) concerns a different correlation.

| Result | Lean statement or source |
| --- | --- |
| Two parts on $\mathbb Z/N\mathbb Z$ for every sufficiently large $N$ | `theorem_1_1`, [passage to arbitrary lengths](Pythagorean/FHCyclic.lean) |
| One common smoothing kernel on a prime cycle for all prefixes | `prime_cycle`, [explicit multiplier version](Pythagorean/FHStructure.lean) |
| The prescribed kernels from (3.8), including the canonical parameters | [theorem_3_3 and theorem_8_1](Pythagorean/FHSpecified.lean) |
| Three parts with $Q,R$ fixed before the length | `theorem_2_1`, [fixed smoothing parameters](Pythagorean/FHFixed.lean) |
| Error controlled simultaneously over every prefix of every sufficiently large prime cycle | [maximal_law and maximal_plans](Pythagorean/FHMaximal.lean), [proof of the strengthening](fixed-parameters.md) |
| Three parts with a separate choice for each prefix | `theorem_2_1_by_length`, [general measurable families](Pythagorean/FHStrong.lean) |
| Unconditional $U^2$ cases | [structure_two](Pythagorean/FHStructure.lean) for prime cycles, `theorem_1_1_two` for all lengths and `theorem_2_1_two` for laws |
| From $U^2$ to any fixed order for the same smoothing | [upgrade](Pythagorean/FHUpgrade.lean) |
| Aperiodicity and the normalized interval norm | [theorem_2_5 and interval_inverse](Pythagorean/FHAperiodic.lean), [aperiodic_iff and interval_upgrade](Pythagorean/FHUniformity.lean) |
| Composition with the Pythagorean argument | [partitionRegular_of_inverse](Pythagorean/FHConclusion.lean) and [the versions for the equivalent inputs](Pythagorean/FHInputs.lean) |

The comparison is with [Frantzikinakis and Host, Theorem 1.1](https://arxiv.org/pdf/1403.0945#page=2), [Theorem 2.1](https://arxiv.org/pdf/1403.0945#page=7) and [Theorem 8.1](https://arxiv.org/pdf/1403.0945#page=47). The common-kernel argument chooses the integer parameters directly. The separate proof of `theorem_8_1` uses the least factorial in (3.2) and the rounded radius in (3.3). In the three-component theorem the complexity bound precedes both the probability law and the lengths. The proof of `theorem_2_1` selects $Q,R$ for each law before the lengths. The shorter proof of `theorem_2_1_by_length` permits a length-dependent selection as in [§8.10, equations (8.19)–(8.20)](https://arxiv.org/pdf/1403.0945#page=53).

The public statements can be inspected after building the corresponding modules.

```lean
import Pythagorean.FrantzikinakisHost
import Pythagorean.HKFiniteIff
import Pythagorean.FHUniformity

open Pythagorean.Cube
#check FH.theorem_1_1
#check FH.prime_cycle
#check FH.theorem_3_3
#check FH.theorem_8_1
#print FH.Cycles.Decomposition
#check FH.theorem_2_1
#check FH.maximal_law
#check FH.theorem_2_1_by_length
#check FH.Plan.spectrum_card
#check FH.theorem_1_1_two
#check FH.theorem_2_1_two
#check FH.theorem_2_5
#check FH.interval_inverse
#check FH.aperiodic_iff_two
#check FH.interval_upgrade
#check Scale.module_iff
#check Scale.finite_iff
```

## Conventions

* [Multiplicative](Pythagorean/FHPrefix.lean) means $|f(n)|\le 1$ for positive $n$ and $f(mn)=f(m)f(n)$ for coprime positive $m,n$. It covers zeros and does not require complete multiplicativity. The value at zero is ignored. [The space of laws](Pythagorean/FHLaw.lean) uses the representative $f(0)=0$. [FHSpace](Pythagorean/FHSpace.lean) shows compactness for pointwise convergence and provides a map from bounded multiplicative `ArithmeticFunction ℂ` values.
* The representatives of a cycle of size $M$ are $1,\dots,M$. The function $\operatorname{cut}_{N,M} f$ vanishes off $[1,N]$. When $N=M$, the residue zero represents $M$. The normalization of every cyclic mean is $1/M$.
* Write $\Delta_h u(x)=u(x+h)\overline{u(x)}$. With $s=d+1$, the [internal moment](Pythagorean/CubeBound.lean) is $\|u\|_{U^s}^{2^s}$. [FHGowers](Pythagorean/FHGowers.lean) takes the positive root, checks $U^1$ and the recursion, and proves the equivalence of the two bounds.
* The Fourier transform uses the positive sign. The spectral statement is symmetric under changing the sign.

## What is assumed

Fix a sequence of primes $M_i$ tending to infinity along a free ultrafilter. An array is a sequence $f_i:\mathbb Z/M_i\mathbb Z\to\mathbb C$. Limits below are along this ultrafilter. A null array of index $d$ has $U^{d+1}$ norm tending to zero. A phase takes values in the unit circle.

A phase $p$ is **lower** at index $d$ if $\mathbb E f_i p_i\to0$ for every disk-valued null array of index $d$. A character at index $d$ is a phase whose derivative $\Delta_h p$ is lower at that index for **every sequence of shifts** $h=(h_i)$. The assumed implication for $d\ge1$ is

$$
 |f_i|\le1,\quad \|f_i\|_{U^{d+1}}\to0,\quad
 \|f_i\|_{U^{d+2}}\not\to0
 \quad\Longrightarrow\quad
 \exists p\text{ a character at index }d,\quad \mathbb E f_i p_i\not\to0.
$$

Here and below $\mathbb E f_i p_i$ means the average of the product. The pairing is bilinear. One can conjugate a character to use the sesquilinear convention. The hypothesis has no reference to primes acting by dilation, multiplicative functions, kernels, or Pythagorean triples.

[HKModule](Pythagorean/HKModule.lean) gives two equivalent formulations. One tests against $p_i b_i$, allowing a bounded coefficient $b$ from the lower factor. The other requires that demodulation by a suitable phase leaves positive lower-order norm in the limit. [Ordinary Fourier analysis](Pythagorean/HKBase.lean) supplies the $U^2$ base case.

This formulation is motivated by [Szegedy, Definition 3.5 and Theorems 15–16](https://arxiv.org/pdf/1203.2260#page=38). An implementation via that theory would need the passage between arrays and measurable representatives, including the factor characterization and the rank-one decomposition. This is not a Lean formalization of those theorems or a direct appeal to the classical Host–Kra theorem for a single transformation.

### An equivalent finite testing formulation

[HKFinite](Pythagorean/HKFinite.lean) states an alternative additive input. It is a schema of finite tests, with no ultrafilter in its statement. It does not give numerical bounds. Set $\tau_j=1/(j+1)$ and write $D_d(g)=\|g\|_{U^{d+1}}^{2^{d+1}}$.

A test list consists of an integer $r$ and finitely many pairs $(k,l)$. For a disk-valued $f$, passing it means finding one phase $p$ with $|\mathbb E fp|\ge\tau_r$ and, for every listed pair,

$$
 \forall h,\ \forall |g|\le1,\qquad
 D_d(g)\le\tau_l \quad\Longrightarrow\quad
 |\mathbb E g\Delta_h p|\le\tau_k .
$$

Let $B$ be any set of permitted lists with the following stopping property. For every proposed $r$ and every sequence $a(0),a(1),\ldots$ of input thresholds, some list $(r,\{(k,a(k)):k<m\})$ belongs to $B$. The finite inverse statement asks, for each $d\ge1$, positive $\varepsilon$ and such $B$, for a finite collection of permitted lists. On every sufficiently large prime cycle, every disk-valued $f$ with $D_{d+1}(f)\ge\varepsilon$ must pass at least one of them. Thus the dependence of the input thresholds on the character can be kept in the statement without choosing a universal rate in advance.

* [From the limit to finite lists](Pythagorean/HKExtract.lean), enumerate the countable set of test lists. Failure would give a sequence of functions defeating successively longer initial segments. A correlating character in the limit has, for each output tolerance, an input tolerance that works eventually and uniformly in all shifts and tests. Otherwise [diagonal selection](Pythagorean/HKControl.lean) produces a null test violating the lower-factor condition. The stopping property now gives a single permitted list that is eventually passed.
* [From finite lists to the limit](Pythagorean/HKFiniteIff.lean), take $B$ to be the lists that eventually fail. If $B$ misses all finite prefixes of some proposed thresholds, every prefix is eventually passed, by the ultrafilter property. Simultaneous selection gives one correlating phase array whose derivatives satisfy all the required tests. If $B$ satisfies the stopping property, the finite inverse statement instead gives a finite collection whose members all eventually fail, a contradiction.

The equivalence concerns an additive Fourier inverse theorem. It leaves the inverse assumption in place. It does not supply an inverse theorem for a three-point multiplicative action.

### How to read the assumption against the literature

The following comparison is mathematical background. The cited ultraproduct results are outside the Lean development.

Take the ultraproduct of the cycles and the bounded measurable function represented by $f_i$. By [the correspondence in §§3.2–3.3](https://arxiv.org/pdf/1203.2260#page=33), its $U^{d+2}$ norm is nonzero if the finite norms fail to tend to zero. [Theorem 15(2)](https://arxiv.org/pdf/1203.2260#page=34) gives a nonzero projection onto $\mathcal F_{d+1}$. By [Theorem 16](https://arxiv.org/pdf/1203.2260#page=40), one component in a rank-one module is nonzero. Consequently there is a nonzero pairing with $\phi b$, where $\phi$ is a character of order $d+1$ and $b$ is $\mathcal F_d$-measurable. Truncate the coefficient in $L^2$ and rescale it to be disk-valued while preserving a nonzero pairing. Conjugate both factors if needed for our pairing convention.

Bounded measurable representatives can be lifted to arrays, projecting to the disk and normalizing the phase to modulus one on the finite cycles. Use $1$ where the phase lift vanishes. The resulting phase still represents $\phi$ almost everywhere. For every sequence of translations, the derivative then represents the corresponding derivative of $\phi$. That derivative and $b$ are $\mathcal F_d$-measurable. Applying Theorem 15(2) to each $U^{d+1}$-null test gives the required orthogonality for both. This is the module hypothesis of [HKModule](Pythagorean/HKModule.lean). No simultaneous choice of exceptional sets for all translations is needed, since each test is an assertion about a separate integral.

## Why distinct dilations separate

The [factor induction](Pythagorean/HKHierarchy.lean) gives the algebra of lower phases and a dichotomy. At index $d\ge1$ a character is lower or has vanishing $U^{d+1}$ norm. For the algebra, use the derivative identity to show that multiplication by a character preserves nullity at the next index. Detection then implies stability for every lower phase there. The [descent argument](Pythagorean/HKRank.lean) uses translation averaging to show that a character with a nonvanishing mean is lower.

For a character $p$ at index $d$, let $P(a)$ be the class of $t\mapsto p(at)$ modulo lower phases. Use additive notation in this quotient. Translations of $p$ leave this class unchanged, since they introduce a lower derivative. Every fixed positive dilation is eventually a permutation on the prime cycles.

Here is the key averaging argument. Write the $(d+2)$-dimensional cube average of $p$ with its base point translated by $at$ and each of its independent increments translated by $t$. For fixed base point and increments, the product as a function of $t$ represents

$$
 \sum_{j=0}^{d+2}(-1)^{d+2-j}\binom{d+2}{j}P(a+j).
$$

The sign convention comes from taking $\Delta_h$ in each direction. Choose a representative $q$ of this class. Multiply by $\bar q$ and test against any null array at index $d$. The average over $t$ tends to zero for every choice of the other parameters. Choosing a maximizer separately on each finite cycle justifies averaging over those parameters. In the opposite order the translated cube is independent of $t$ and equals $\|p_i\|_{U^{d+2}}^{2^{d+2}}$. This quantity stays bounded away from zero along the ultrafilter by [Character.nonnul](Pythagorean/HKRank.lean). Therefore $\bar q$ is lower, and the displayed finite difference is zero. Lean implements the induction in [HKTable](Pythagorean/HKTable.lean) and [HKAverage](Pythagorean/HKAverage.lean).

If $P(m)=P(n)$ for $m<n$, dilation gives $P(mx)=P(nx)$ for every $x$. For a polynomial sequence of degree at most $k$, taking the top difference shows that $n^k-m^k$ kills the leading difference. Lowering the degree inductively gives a single positive integer killing every value, since $P(0)=0$. A polynomial sequence with this property is periodic, by induction on the difference sequence. Thus $P(r)=0$ for some $r>0$. Pulling back by this dilation makes $p$ lower. This [finite-difference argument](Pythagorean/HKPolynomial.lean) works in an arbitrary abelian group, including groups with torsion.

Consequently the ratio $p(m\,\cdot)/p(n\,\cdot)$ of distinct dilates of a genuinely higher character has vanishing lower norm, by the dichotomy. This is [Character.uncorrelated](Pythagorean/HKSeparate.lean). The proof uses polynomiality only. It does not require a formula for the action of each dilation on the quotient.


## Where multiplicativity enters

The [Kátai criterion](Pythagorean/FHKatai.lean) allows the multiplicative function and the interval length to vary along the sequence. If every pair of distinct primes $p<q$ satisfies

$$
 \frac1{M_i}\sum_{n\le N_i/q} g_i(pn)\overline{g_i(qn)}\to0,
$$

then $M_i^{-1}\sum_{n\le N_i} f_i(n)g_i(n)\to0$. The proof weights by the number of prime divisors in a finite sample with large reciprocal mass. For a finite prime sample $S$ of reciprocal mass $H$, the [finite variance estimate](Pythagorean/FHPrimeSample.lean) gives

$$
\sum_{n=1}^{M}\left(\sum_{p\in S}1_{p\mid n}-H\right)^2\le 2MH
\quad\text{for } M\ge 2|S|.
$$

For the second moment, distinct primes give at most $M/(pq)$ multiples and equal primes at most $M/p$. The first moment is at least $MH-|S|$. Expanding the square gives the claim. This [bounds the cost](Pythagorean/FHDivisors.lean) of replacing the constant weight by the divisor count, even on a shorter prefix. The [coprime correction](Pythagorean/FHReplace.lean) costs at most $2/p^2$ per sampled prime, since the exceptional terms have $p^2$ dividing the original integer. After Cauchy–Schwarz, the [off-diagonal averages](Pythagorean/FHOff.lean) tend to zero, while the diagonal is at most the reciprocal mass.

There are two applications.

1. For a genuinely higher character, the preceding dilation argument makes each ratio $U^2$-uniform. The [moving interval bound](Pythagorean/FHInterval.lean) supplies the required cancellation on prefixes. This gives orthogonality to the multiplicative function and [every translate of the character](Pythagorean/FHCharacter.lean).
2. For an ordinary character of frequency $a_i$, a persistent correlation implies that some pair of prime dilates has a persistent geometric sum. The [chord estimate](Pythagorean/FHChord.lean) implies that $r a_i$ has bounded distance to zero modulo $M_i$ for a fixed $r=q-p$. This is [frequency](Pythagorean/FHMajor.lean).

## Smoothing, upgrading and taking the finite statement

For a period $Q$ invertible modulo $M$ and $2W\le M$, write $|b|_M$ for the distance of a residue to zero. The Fejér kernel and its multiplier are

$$
 K_{Q,W}(x)=\frac1W\left|\sum_{j=0}^{W-1} e^{2\pi i jQ^{-1}x/M}\right|^2,\qquad
 \widehat K_{Q,W}(a)=\frac{(W-|Qa|_M)_+}{W}.
$$

[Positivity](Pythagorean/FHFejer.lean), the [exact multiplier and unit mean](Pythagorean/FHMultiplier.lean), the [rational arcs](Pythagorean/FHArc.lean) and the [translation estimate](Pythagorean/FejerKernel.lean) are proved separately. The kernel has [exactly $2W-1$ Fourier frequencies](Pythagorean/FHSupport.lean), and smoothing uses at most this many. Suppose $Q_i$ is eventually divisible by every fixed integer and $Q_i/W_i\to0$. At every persistent frequency the multiplier tends to one. At all other frequencies the original coefficient tends to zero. Parseval and the fourth moment then give a $U^2$-uniform remainder.

For any kernel with normalized $L^1$ norm one, put $u=\operatorname{cut} f$ and $v=(u-K*u)/2$. The factor $1/2$ puts $v$ in the unit disk. Suppose $v$ is null at index $d\ge1$ but fails at index $d+1$. The assumed inverse theorem supplies a character $p$ at index $d$ correlating with $v$. It cannot be lower. Every translate pairs to zero in the limit with $u$. Choosing a maximizing translate on each cycle and using the kernel norm shows that [the smoothed part also pairs to zero](Pythagorean/FHFiltered.lean), a contradiction. This is why [the upgrade](Pythagorean/FHUpgrade.lean) applies to a kernel that varies with the function and the cycle.

Failure of a [finite threshold](Pythagorean/FHThreshold.lean) would give counterexamples with $(i+1)!\mid Q_i$ and $(i+1)Q_i\le W_i$. These are exactly the conditions above. Hence one choice of parameters works simultaneously for all sufficiently large prime cycles, all $N\le M$ and all the multiplicative functions. There is no effective numerical value for the threshold in this argument.

## The prescribed smoothing in (3.8)

Fix any choice of a prime $M(N)\ge N$ for each length. The [unconditional large spectrum bound](Pythagorean/FHCover.lean) gives a factorial $q$ for which $|qa|_{M(N)}$ is eventually bounded on the union of all spectra at threshold $\theta^2$. We take $Q$ to be the least such factorial. The [integer radius](Pythagorean/FHCanonical.lean) is the least eventual upper bound on the lengths $|Qa|_{M(N)}$, the integer form of their limsup. If there are no large coefficients we take the maximum to be zero. With radius $b$, set $V=1+\lceil b/Q\rceil$ and $W=QV\lceil 1/\theta^4\rceil$.

The [monotonicity proof](Pythagorean/FHCanonicalOrder.lean) uses the fact that a bounded cyclic length multiplies exactly by a fixed integer on all sufficiently long cycles. This gives divisibility of successive denominators and monotonicity of $V$ as $\theta$ decreases. The gain of the enlarged kernel therefore increases pointwise. On the covered spectrum, the distance of the multiplier to $1$ is at most $\theta^4$. On its complement the input coefficients have magnitude below $\theta^2$. [Parseval](Pythagorean/FHEnlarge.lean) gives the unconditional $U^2$ estimate. The [upgrade for a general smoothing](Pythagorean/FHTuned.lean) then works for every sufficiently small $\theta$, uniformly in the choice of the cycle sequence. The [combined statements](Pythagorean/FHSpecified.lean) give Theorems 3.3 and 8.1.

## Two further conclusions

**All lengths.** Choose a prime $N<M\le 2N$. For every positive tolerance the [comparison lemma](Pythagorean/FHCompare.lean) bounds the moment on the shorter cycle by the tolerance plus a constant times the moment on the larger cycle, uniformly after restriction to any prefix. At order two, test against the maximizing Fourier character on the shorter cycle. The [twisted moving average](Pythagorean/FHTwist.lean) on the larger cycle has mean square controlled by $U^2$ and its modulus changes by at most $2/M$ per step. This avoids identifying frequencies from different cycles. At higher orders a shift $t$ has an unwrapped part and a wrapped part. The [identity for the derivative](Pythagorean/FHRestrict.lean) is a sum of a prefix and a difference of two prefixes. An [elementary mixed-moment bound](Pythagorean/FHMixed.lean) controls the resulting sum. This yields [the full cyclic restriction estimate](Pythagorean/FHTransfer.lean) for functions bounded by two.

**Averaged error at one length.** Refine the period by divisibility and increase $W/Q$. The [multipliers are ordered](Pythagorean/FHMonotone.lean). With $g,g'$ denoting successive smoothings, Parseval implies

$$\|g'-g\|_2^2\le \|g'\|_2^2-\|g\|_2^2.$$

Choose the next stage to make $u-g'$ as uniform as required by the current parameters. If the average $L^1$ error exceeds $\varepsilon$, the [expected squared norm increases](Pythagorean/FHIncrement.lean) by more than $\varepsilon^2$. It cannot exceed one. The [finite induction](Pythagorean/FHIteration.lean) therefore supplies two common kernels. The three pieces are $g$, $u-g'$ and $g'-g$. The error estimate is averaged over the probability law. The uniformity and structured estimates hold for each function individually.

**One choice over all lengths.** The energy increment just described compares successive kernels on a single cycle. To choose the same parameters on different cycles, take a finite list of kernel pairs and allow a different length for every pair. Split $n=dr$ where $d$ contains exactly the prime powers of $n$ with primes up to a cutoff $K$. Sampling several cutoffs and using $f(dr)=f(d)f(r)$ reduces the different lengths to a common short interval in $d$. A Gram estimate there bounds the sum of the errors for every assignment of lengths. Taking a separate supremum for each pair and integrating over the law gives a pair with small error simultaneously over the whole tail. See the [proof with the order of choices and constants](fixed-parameters.md).

## Testing the structure theorem on arithmetic progressions

[Frantzikinakis and Host, Theorem 2.5](https://arxiv.org/pdf/1403.0945#page=10) gives a useful test of both the decomposition and the choice of norm. A bounded multiplicative function $f$ is aperiodic if

$$
 \lim_{X\to\infty} \frac{1}{X}\sum_{n=1}^X f(qn+b)=0
 \qquad\text{for every }q,b\ge1.
$$

For the [normalized interval norm](Pythagorean/FHAperiodic.lean), Lean takes the admissible ambient length $D=2N+1$ in [§2.1](https://arxiv.org/pdf/1403.0945#page=5). It divides the cyclic $U^s$ norm of the extension by zero by the cyclic $U^s$ norm of $1_{[1,N]}$ on that same group. The denominator lies between $1/3$ and $1$ for $N>0$. The lower bound follows by comparing with $N/(2N+1)$, the mean of the indicator.

**Finite inverse statement.** Given $s\ge2$ and $\varepsilon>0$, there are $q,L\ge1$ and $\delta>0$ so that every $N\ge L$ and every bounded multiplicative $f$ with $\|f\|_{U^s[N]}\ge\varepsilon$ admit $1\le b\le q$ and $X$ satisfying

$$
 qX+b\le N,\qquad
 \left|\sum_{n=1}^X f(qn+b)\right|>\delta N.
$$

The **same** $q$ works for all the functions and lengths. The progression has more than $\delta N$ terms by boundedness. No numerical rate for $q,L,\delta$ is claimed.

To see this, take a prime $D<M\le2D$ and the two-part decomposition on that cycle. Suppose the progression tests are all small. [Converting progressions into residue classes](Pythagorean/FHProgressionMeans.lean) loses at most one initial term per class. Each interval in a residue class is a difference of two initial sums. Partition $[1,N]$ into short intervals intersected with classes modulo the common period $q$. The slow variation of the kernel then makes the entire smoothing small in supremum norm, by the [kernel estimate](Pythagorean/CubeSmooth.lean). The [powered triangle bound](Pythagorean/FHTriangle.lean) gives a small moment for the input on the prime cycle. [Restriction](Pythagorean/FHResidueInverse.lean) brings it back to $D$. This argument applies to any $D\ge N$ for the unnormalized cyclic statement.

For an aperiodic function, the finitely many progression averages give small partial sums uniformly in the endpoint after dividing by $N$. This proves Theorem 2.5. For the converse, the [periodic test estimate](Pythagorean/FHPeriodicTest.lean) bounds the partial sums directly by $U^2$ uniformity. The converse holds for all disk-valued functions. [FHUniformity](Pythagorean/FHUniformity.lean) combines these statements to prove the equivalence, and to show that for multiplicative functions, sufficiently small $U^2[N]$ implies small $U^s[N]$, uniformly for all large $N$.

The $U^2$ equivalence is unconditional. The higher-order direction from progression means to Gowers uniformity takes the same additive inverse input as the structure theorem. This application uses ordinary one-variable progression means. It makes no assertion about a three-point correlation for a multiplicative action.

## Where this enters the Pythagorean proof

[Cube.Structure](Pythagorean/CubeStructure.lean) asks only for a common slow convolution kernel for completely multiplicative phases, with a small $U^{d+1}$ remainder on prime cycles $N<M\le BN$. [FHConclusion](Pythagorean/FHConclusion.lean) specializes the two-part construction to these phases. The implication can be inspected separately.

```lean
import Pythagorean.FHConclusion

#check Pythagorean.Cube.FH.fejer_of_inverse
#check Pythagorean.Cube.FH.structure_of_inverse
#check Pythagorean.partitionRegular_of_inverse
```

The final implication uses the [existing reduction](Pythagorean/CyclicOnly.lean). It does not use the three-component theorem, the fixed-parameter argument or transfer to composite cycles.

## Checking the dependency

For the structure theorem alone, [CheckFH.lean](CheckFH.lean) checks two formulations against the public interface. The first uses Mathlib's arithmetic functions. The second expands the structured estimates and uses the actual convolutions on the cycle. These checks only import the structure theorem. Run from the Lean directory with the pinned dependencies installed.

```sh
lake build Pythagorean.FrantzikinakisHost
lake env lean CheckFH.lean
```

For the interval corollary, build `Pythagorean.FHUniformity` separately. For the Pythagorean application and the project-wide audit, run `lake build` and `lake env lean Check.lean`. The audit checks project axioms and theorem dependencies. The final printed statements expose the inverse hypothesis explicitly. The standard Lean axioms allowed by the audit do not discharge that hypothesis.

