# Arbitrary scalar displacements over the real height

Verification worker, 2026-12-30 06:33 UTC. I reviewed the completed proof in squares-real-unrestricted.tex including the upper cofactor sieve, the variance estimate on the projective groups and both passes between scales. Earlier dependencies are covered by notes 70 and 74. I found no failing implication in the claimed scalar theorem.

## Primitive normalization and cofactor sieve

For one chosen balanced generator of norm $q$, the input $z=M_\pi w$ with $w$ as specified is primitive away from $q$ by invertibility. It is primitive at $q$ by $q^2\nmid Q_i(z)$. Oddness at one form gives oddness at all three. Distinct projective roots ensure that $q$ occurs precisely once in the whole product. The scaled smooth weight on $w$ at radius $\sqrt{X/q}$ has integral one in the scaled variables, with compact annular support and derivative bounds uniform in the generators. Opposite parity followed by excluding common odd divisors has density $\tfrac12\prod_{\ell>2}(1-\ell^{-2})$. The common divisor tail costs $O((X/q)/A)$ above $A$ because the origin is excluded. The extra $q$-divisibility exclusion costs $O(X/q^2)$ by the norm bound, proving the mass lower bound uniformly.

A prime $p>X^{1-\beta}$ on the required inputs leaves a cofactor $d\le X^\beta$ supported on the split primes and prime to $q$. Thus $D_d=1$ and no mark $D_{\ell^{v_\ell(d)+1}}$ occurs if $\zeta<1-\beta$. Multiplying marks on $D_d=1$ gives $D_{de}$ exactly. Even block truncations are nonnegative for all assignments, so summing over cofactors is a pointwise upper bound on the required events. The block orders and $\zeta$ may be fixed using $\sigma$ alone. This keeps the constants independent of the final small choice of $\beta$.

In the first model each split root direction has primitive local density $(\ell-1)/\ell^2$ at level one and unique lifting of the direction gives the factor $\ell^{1-a}$. In the second model a primitive singular residue of the $i$-algebra remains singular under unit multiplication and cannot meet a $j$-root. On a unit vector the projective unit group acts transitively. Its size is $\ell^{a-1}(\ell-\chi_i(\ell))$ by the split or inert unit counts. There are exactly two $j$-roots, both units, giving the displayed second-model formula.

Conditional on positive-probability $D_d=1$ the marks are independent across primes with probability $1/\ell$ on $\ell\mid d$ and the stated $b_\ell$ otherwise. These are at most $1/2$ since the relevant odd split primes are at least five. The expected upper sieve product costs $O(1/\log X)$ up to factors $1+C/\ell$ over the primes of $dH_0$. The divisor sum follows by bounding it by the Euler product over split primes up to $X^\beta$, using $\sum_{\ell\in S_j,\ell\le Y}2/\ell=\log\log Y+O(1)$ for large $Y$. In the first regime summing the grid errors over $d,e$ costs $O(X^{2\beta+2\sigma}/\sqrt{X/q})$, negligible. In the second regime the same-form cofactor is already at most $X^{\beta/2}$. For each other slot the extra factor over the prime divisors of $Q_i(w)$ averages to $O(1)$ on the annulus. Indeed a squarefree divisor $d$ of that norm imposes at most $2^{\omega(d)}$ ideal lattices each with minimum length $\gg\sqrt d$, so the expanded series is controlled by $\sum (2C)^{\omega(d)}/d^2$.

## Concentration over the large prime elements

All collected indices with nonzero coefficient are supported on the admissible split primes. Their coefficients are bounded by divisor counts, and their projective unit groups have orders $nX^{o(1)}$ with the corresponding lower bound. Since the indicator on such a group has exactly $2^{\omega(n)}$ occupied classes, every normalized Fourier coefficient is $O(X^{o(1)}/n)$. The additional test on $w$ is precisely coprimality of $Q_i(w)$ to $n$.

For a character of conductor $c$ the relevant sum over $w$ is as in the draft. Orthogonality on the whole dual of $H_c$ counts pairs with equal projective class there. In particular $c\mid\det(w,w')$. The determinant has size $O(K)$, and for each allowed determinant and fixed primitive $w$, the possibilities for $w'$ lie on a line of step $w$ with $|w|\asymp\sqrt K$. Each determinant allows $O(1)$ choices in the support. Thus the sum of squares is $O(X^{o(1)}(1+c/K))$.

For small conductors expand the unit restriction by Möbius inversion. The terms with $b>K^{1/10}$ cost $O(X^{o(1)}K^{-1/10})$ by the squarefree norm bound and the divisor count of $n$. For smaller $b$ with $(b,c)=1$, expand primitivity by summing over common divisors $k$. The tail $k>K^{1/10}$ costs $O(K^{-1/10})$ for each $b$ by counting nonzero multiples. The terms with $(k,c)>1$ vanish. For the others the residue mean modulo $bc$ is zero since the unit character is nontrivial, and the grid error is $O(bc/(k\sqrt K))$ after normalization. Since $bc\le K^{1/5}$ this proves the claimed small-conductor estimate.

For a given conductor $c$, summing the coefficient bounds over multiples of $c$ costs at most $X^{o(1)}/c$. Taking the triangle inequality on that conductor before squaring gives total variance at most
\[
 X^{o(1)}
  \left(K^{-1/5}\sum_{c\le K^{1/10}}c^{-1}
       +\sum_{K^{1/10}<c\le D_0}(1+c/K)c^{-2}\right)
             \ll X^{o(1)}K^{-1/10}.
\]
All $X^{o(1)}$ terms are harmless after fixing $\beta$ since $K\gg X^{\beta/4}$.

For the lattice comparison the independent unit replacements are consistent over prime powers. They have no effect on the chosen actual generators since $q>D_0$. Each pair of centred summands after integration over replacements is periodic modulo $\operatorname{lcm}(n,n')$ and bounded absolutely before the coefficients. Summing the normalized grid errors gives $O(X^{o(1)}D_0^4/R)$, again a power saving. The variance sum over actual generators is dominated by the whole box because all squared deviations are nonnegative. After Chebyshev at fixed $\beta$, division by the scale $R^2$ and summing the $O(\log X)$ dyadic blocks, the discarded primes have reciprocal sum $o(1)$. The upper bound for the remaining primes has constant independent of $\beta$, allowing one final choice for all slots.

## Returning to a smaller scale

Each retained input gives a single occurrence of $q$ with coefficient bounded away from zero. The other absolute coefficients are at most two, and the total logarithmic weight of all factors is at most $3\log X$. Thus $q\ge X^{1/(2a)}$ and $r(q)\ge1$ force another factor $p$ with $r(p)>b r(q)$ by boundedness of the displacement and the given choice of $b$.

In the outward pass take $X=e^{aT}$. For fixed $p\ne q$, each pulled-back line has shortest length at least a constant times $\sqrt{p/q}$ by the nonvanishing norm. With $K=X/q$ the error $\sqrt{Kq/p}$ is absorbed in $K/p$ because $q^2p\le X$ in the retained range. Thus each event costs $O(X/(qp))$ and the lower mass for the chosen $q$ forces a fixed positive reciprocal sum of the other large values.

In the inward pass, for each fixed slot the retained sets for different primes in the indicated interval are disjoint, since two such primes could not divide its value of size at most $X$. The union is covered by the smaller-prime divisibility events. Their weights are bounded by $O(X/p)$ by the norm estimate. The exceptional reciprocal sum is independent of the threshold $M$, giving the inward inequality uniformly for $M\ge1$ even after counting all three slots.

The number of iterations depends only on the fixed constants, making the accumulated error $o(1)$ even if the fixed multiplicative constant is large. Under the contradictory bound for $R_g(T)$ all intermediate thresholds exceed one and the final threshold exceeds $R_g(T/2)$, forcing an empty final sum. This establishes the dyadic upper recursion and therefore fixed polynomial growth in $T$ for $R_g(T)$. The scale theorem of note 74 gives the logarithmic conclusion. The recurrence consequence follows as in note 70. This step is scalar, since simultaneous escape for several real linear functionals does not follow from separate unboundedness.

## Source digest

    a7de5d37b85ad0f754fe76048be0346fdded2bef6cb13bffc973804b14cee31c  exploration/simplification-dec30/squares-real-unrestricted.tex
