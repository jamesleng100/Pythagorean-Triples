# Alignment for bounded sums of elements of a multiplicative group

Research note, 2026-12-30, 02:43 UTC onward. This extends the slope test of the companion note on unit equations to matrices with multiple entries per row. Constants in this argument need not be effective.

## Statement

Let $F$ have characteristic zero and let $\Gamma\le F^\times$ have finite rational rank. Enlarge $\Gamma$ by $-1$. For a fixed integer $B\ge1$ write $\Sigma_B(\Gamma)$ for sums of at most $B$ elements of $\Gamma$, including the empty sum. Put $s=2mn/(m^2+n^2)$ and $t=(m^2-n^2)/(m^2+n^2)$, so $s^2+t^2=1$. Use logarithmic absolute heights $h$ and multiplicative heights $H=\exp h$.

**Proposition.** For fixed $B,\Gamma$, outside $O((1+\log N)^C)$ slopes $n/m$ on $1\le n<m\le N$, every solution
$$
   s^2a+t^2b+c=0,\qquad a,b,c\in\Sigma_B(\Gamma)
$$
satisfies $a=b=-c$. The exception works simultaneously for all such entries. Also, the number of $u\in\mathbb Q^\times$ with $h(u)\le L$ and $u a+b=0$ for some nonzero $a,b\in\Sigma_B(\Gamma)$ is $O((1+L)^C)$. The constants depend on $B,\Gamma$.

## Height estimate

Call a vanishing sum of nonzero terms minimal if no nonempty proper subsum vanishes. For a number field $K$ with a fixed finite set of places $S$ containing the infinite places, every minimal relation
$$
 \sum_{i=1}^m c_i x_i=0,\qquad
 c_i\in K^\times,\quad x_i\in\mathcal O_{K,S}^\times
$$
satisfies $\max_{i,j} h(x_i/x_j)\ll_{K,S,m}1+\max_i h(c_i)$.

To prove this, write $y_i=c_i x_i$ and $A=1+\max_i h(c_i)$. The case $m=2$ is immediate. For $m\ge3$ use induction. Put $n=m-1$, $Y=(y_1,\ldots,y_n)$, $y_m=-\sum_{i\le n} y_i$. At each $v\in S$ choose the $n$ forms among $y_1,\ldots,y_m$ left after omitting one of maximal local absolute value. These are independent forms in $Y$. With product-formula normalized absolute values, $\|Y\|_v=\max_{i\le n}|y_i|_v$ and $H(Y)=\prod_v\|Y\|_v$, they satisfy
$$
 \prod_{v\in S}\prod_{i\le n}\frac{|L_{iv}(Y)|_v}{\|Y\|_v}
 \le\prod_{v\in S}\frac{\prod_{i\le m}|y_i|_v}{\|Y\|_v^m}
 \le \exp(O_m(A))H(Y)^{-m}.
$$
Outside $S$ each $|y_i|_v=|c_i|_v$, whose absolute logarithms sum to at most $2h(c_i)$ over all places. The last bound follows by the product formula and the bound this gives on $\sum_{v\notin S}\log\|Y\|_v$.

If $h(Y)\ll_m A$ the desired inequality follows directly, since $h(y_i/y_j)\le h(Y)+O_m(1)$. Otherwise the displayed product is at most $H(Y)^{-n-1/2}$ for a sufficiently large constant in the cutoff. There are finitely many choices of the forms. By the [Subspace Theorem as stated by Evertse and Ferretti, (1.1)](https://annals.math.princeton.edu/wp-content/uploads/annals-v177-n2-p04-p.pdf#page=1), $Y$ satisfies one of finitely many fixed nonzero homogeneous linear relations over $K$.

Take one such relation $\sum_{i\le n}d_i y_i=0$ and a minimal subsum on indices $I$ with $d_i\ne0$. Since $2\le|I|<m$, induction with coefficients $d_i c_i$ bounds $h(x_i/x_j)\ll A$ for $i,j\in I$. Fix $j\in I$ and replace this group of terms in the original sum by
$$
        \left(\sum_{i\in I}c_i x_i/x_j\right)x_j.
$$
The coefficient is nonzero by minimality and has height $O(A)$. The compressed relation remains minimal. Induction on this shorter relation and the bounds within $I$ prove the estimate.

## Allowing radicals of units

Suppose now each $x_i$ has some positive power in $\mathcal O_{K,S}^\times$. All ratios in a minimal relation still belong to one fixed unit group of a number field depending only on $K,S,m$. Here are details.

Divide by $x_m$ and rename terms so that $x_m=1$. Let $K_\infty=K(\mu_\infty)$. The finite extension of $K_\infty$ obtained by adjoining all $x_i$ is Galois, and the $x_i$ are eigenvectors for its Galois group since it fixes roots of unity. The eigenspaces for distinct characters form a direct sum. Minimality forces every character to be the one on $x_m=1$. Thus $x_i\in K_\infty$.

The cyclotomic action identifies $G=\operatorname{Gal}(K_\infty/K)$ with an open subgroup of $\widehat{\mathbb Z}^\times$. Fix even $d$ so that the kernel of reduction modulo $d$ lies in $G$. There exists $\tau\in G$ with $\tau-1=du$ for some $u\in\widehat{\mathbb Z}^\times$. Take the component $1+p^{v_p(d)}$ at each $p\mid d$ and the component $2$ elsewhere. For $x=x_i$ and $\sigma\in G$ write $b_\sigma=\sigma(x)/x\in\mu_\infty$. Commutativity gives $b_\sigma^{\tau-1}=b_\tau^{\sigma-1}$, using the residue action on roots of unity. Thus $b_\sigma^d=\zeta^{\sigma-1}$ for $\zeta=b_\tau^{u^{-1}}$. It follows that $x^d/\zeta\in K$ and is a unit off $S$, by raising to a power for which $x$ becomes such a unit. Adjoin to $K$ chosen $d$th roots of finitely many generators of $\mathcal O_{K,S}^\times$, obtaining $E_0$. Then $x_i=\eta_i\omega_i$ with $\eta_i$ a unit of $E_0$ away from the places over $S$ and $\omega_i$ a root of unity. Take $\eta_m=\omega_m=1$.

Choose even $f$ such that the cyclotomic image over $E_0$ contains the kernel of reduction modulo $f$. Let $M$ be the least common multiple of the orders of the $\omega_i$, and $p^a\Vert M$. Write each $\omega_i$ as a power of a primitive $p^a$th root $\zeta$ times a root of order prime to $p$. If $a>v_p(f)$ and $a\ge2$, the degree of $\zeta$ over $E_0(\mu_{M/p})$ is $p$. Indeed each substitution with exponent $1+jp^{a-1}$ fixing the other prime parts is available and $\zeta^p$ is already in that field. Grouping terms by the exponent of $\zeta$ modulo $p$ forces each group to sum to zero. This contradicts minimality since both the exponent zero and a nonzero residue occur.

If $a=1$ and $p\nmid f$, all nonzero residues are available, giving degree $p-1$ over that field. Grouping terms gives a polynomial in $\zeta$ of degree at most $p-1$, nonzero by minimality. It must be a multiple of $1+X+\cdots+X^{p-1}$, hence $p\le m$. This bounds $M$ in terms of $f,m$. Adjoining these finitely many roots of unity gives the required fixed number field. The preceding height estimate on that field now applies to the normalized ratios.

In a fixed group of $S$-units, the number of elements of height $h\le L$ is $O((1+L)^{|S|-1})$ by the lattice of logarithms of units. Thus all ratios in the minimal relation have only polynomially many choices in $A$.
