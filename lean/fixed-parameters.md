# Fixing the parameters in the averaged structure theorem

**Working proof under verification.** The [checked selection at 1daf1e54](https://github.com/jamesleng100/Pythagorean-Triples/actions/runs/53131017125) follows [Frantzikinakis–Host, §8.10, (8.19)](https://arxiv.org/pdf/1403.0945#page=53). It gives one bound $B$, then chooses $Q,R\le B$ after seeing the prefix, the ambient prime and the law. The statement of [Theorem 2.1](https://arxiv.org/pdf/1403.0945#page=7) places $Q,R$ before the length. This note describes a way to make that stronger choice. The goal is to select two fixed Fejér plans for each law, with a common threshold and complexity bound across laws.

## The point of the extra argument

Consider a long finite chain of pairs $P_j\preccurlyeq P'_j$ of smoothing plans. The second has the precision prescribed by the first, as in the ordinary selection argument. Make the periods divisible by all earlier periods. Choose the widths large enough that every later increment has very small sums on all intervals in any progression of each earlier period. Write $e_j$ for the increment applied to $f$ on the $j$th prime cycle, with prefix length $N_j$ and ambient length $M_j$. Here $N_j,M_j$ can differ for every $j$.

Parseval and the ordered multipliers give

$$
 \left(\mathbb E_{M_j}|e_j|\right)^2
 \le \mathbb E_{M_j}|e_j|^2
 \le \Re\frac1{M_j}\sum_{n\le N_j}f(n)\overline{e_j(n)} .
$$

For any one $j$, a lower bound for the left side forces $N_j/M_j$ to be bounded below, since $|e_j|\le2$. The aim is to show that a fixed positive lower bound cannot hold for a large fraction of the indices **for the same $f$**, even with different lengths. Integration over $f$ then rules out choosing a separate bad length for every pair.

## Sampling the small-prime part

Write $d_K(n)=\prod_{p\le K}p^{v_p(n)}$, let $S_K=\{n:d_K(n)\le K\}$ and put $\rho_K=\varphi(K!)/K!$. An integer belongs to $S_K$ precisely when it has a representation $n=dr$ with $d\le K$ and $(r,K!)=1$. The representation is unique. Its natural density is $a_K=\rho_K H_K$, with $H_K=\sum_{d\le K}1/d$.

A uniform lower bound for $a_K$ has a short elementary proof. For $p\le K$ prime, comparison of factorial valuations gives $K v_p(N!)\le4N v_p(K!)$. Thus

$$
 \left(\prod_{n\le N}d_K(n)\right)^K \mid (K!)^{4N}.
$$

For $K>1$ at least half the integers up to $N$ have $d_K(n)\le K^8$. Counting the possible representations with $d\le K^8$ and letting $N$ grow gives $1/2\le\rho_K H_{K^8}$. The harmonic sum is at most $9H_K$.

For fixed $K$ and $L\ge K$, the density of $S_K\cap S_L$ is

$$
 \rho_L\sum_{d\le L}\frac{1_{S_K}(d)}d .
$$

This is because $d_K(dr)=d_K(d)$ for $(r,L!)=1$. The logarithmic average tends to $a_K$. Hence the centered sampling weights at widely separated cutoffs have small pairwise inner products. A finite average of such weights approximates $1$ in mean square, uniformly on every sufficiently long prefix. This step is needed because the correlation could otherwise be carried by the complement of a particular $S_K$.

## Bringing different lengths onto one interval

For a selected $K$, the contribution from $S_K$ to a test against $e_j$ can be written as

$$
 \frac1{N_j}\sum_{\substack{r\le N_j\\(r,K!)=1}}
 f(r) \sum_{d\le \min(K,\lfloor N_j/r\rfloor)}
 f(d)\overline{e_j(rd)} .
$$

Only coprime multiplicativity has been used. Group $r$ by $D=\lfloor N_j/r\rfloor$. For $D<K$ the asymptotic coefficient of a normalized inner average is $\rho_K/(D+1)$. For $D\ge K$ together it is $\rho_K$. These weights sum to $a_K\le1$, and the total weight on bounded $D$ tends to zero. For fixed $K$ there are finitely many counts, so estimates with arbitrarily small additive slack hold uniformly above a length threshold.

At each large $D<K$, choose a maximizing $r_j$ separately for each test. The resulting functions $d\mapsto e_j(r_jd)$ are almost orthogonal on the **same** interval $[1,D]$. Indeed, the earlier test changes slowly along its period on this interval because $r_j D\le N_j$. The later test still has small sums on progressions of this period. To transfer small sums, divide the $d$ interval into blocks of the later period. Coprimality permutes the residues in every block. Values on a residue class can be compared with the corresponding values on the full block of length $r_j$ times the later period, with an error tending to zero as $D$ grows. The finite Gram bound now applies to the single vector $(f(d))_{d\le D}$.

The order of choices matters. First choose the number of tests, then their periods and widths, then a lower cutoff for $D$, then the finite collection of sampling cutoffs, and finally the minimum length. All these choices must precede the law. The pair chosen from the finite list may depend on the law.

