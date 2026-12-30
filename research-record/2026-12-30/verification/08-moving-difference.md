# Tight labels and a moving difference

Reviewed 2026-12-30 around 02:33–02:36 UTC. This checks the ordinary rational cocycle argument with the shorter moving-difference proof.

| Source | SHA-256 at review |
| --- | --- |
| `exploration/ordinary-tight.tex` | `c0369e3f1042dd2a9349424fabc348acdec5612b5ae1f021f4558ef127ea62d8` |
| `exploration/simplification-dec30/moving-difference.tex` | `ba4a278d82a77065f753e2bde3134f6b49a7e8642e3de92acb0517f87a4d8e42` |

## Hypotheses

Use a standard probability base, countably enumerated rational vector spaces with measurable operations, and a genuine measurable cocycle of isomorphisms. Write $U_qv(b)=h(q,b)v(T_q b)$, $R_q=q^{-2}U_q$, and $r=2mn/(m^2-n^2)$. The no-atom assumption is
$$
 \mathbb E_N\beta\{U_r v=w\ne0\}=o(1)
$$
for all fixed sections $v,w$. Partial sections can be extended by zero. The scalar inputs used below are the separated-ratio estimate, the finite-cell concentration estimate, equality of leg drifts, and the uniform linear-forms argument in the manuscript. The spectral arguments concern the action on graph indicators with counting measure in the fibres. No vector norm on a rational label is required.

## Checks on tightness

For $L=R,U$, define $W(L)$ by essential union of supports of the spectral subspace of pretentious characters. Graphs disjoint from it have averages tending to zero in norm along every separated ratio by the scalar estimate. Testing against boundedly many graph indicators allows targets depending arbitrarily on $N$. To prove the converse, cover almost all a graph in the support by finitely many level sets $|F|>\eta$ of vectors in that subspace. For the leg ratio and its inverse the mean on any fixed positive-mass residue and slope cell has a norm limit. The two drifts cancel, the finite Euler model has limiting cell means, and dominated convergence applies to the spectral measure of each $F$. The transported level sets are therefore covered to any fixed accuracy by fixed sets of finite measure, using a slightly lower threshold. Each such set is exhausted by finite section lists. For other ratios use one actual translate per cell in place of a limiting vector. Averaging over the representative costs at most twice the cell variance. This gives fixed sections translated by possibly moving times.

Finite lists can be added and multiplied by rationals, so the tight set is a rational subspace fibrewise. Countable test sections suffice. The no-atom assumption gives $W(U)=\{0\}$. Even without it, a common nonzero tight section for $U,R$ would force $U_rv=r^2R_rv$ with both sides controlled by finite lists. At each point such a nonzero pair fixes at most one $r$. The maximal atom of $r$ is $O(1/N)$ because $r$ determines the slope $n/m$ uniquely and each slope occurs at most $N$ times.

The uniform character estimate for the leg ratio requires the **moving** linear-forms argument. Given pointwise convergence $\xi_N\to\xi\notin\mathscr P$, a nonvanishing mean on intervals along a fixed progression gives a fixed character and a bounded sequence of real twists by truncating valuations at the modulus and applying the manuscript's Halász estimate. A convergent subsequence of twists then gives finite pretentious distance for $\xi$ by Fatou. The resulting progression cancellation permits the uniform Gowers argument with the four nonproportional forms $m,n,m+n,m-n$. For a weakly convergent sequence $\sigma_N\to\sigma$ of bounded positive measures with $\sigma(\mathscr P)=0$, the corresponding norm estimate follows by applying the closed-set bound to the decreasing closed tails
$$
 \overline{\bigcup_{N\ge J}
       \{\xi:|\mathbb E_N\xi(r)|\ge\eta\}}.
$$
Their intersection is in $\mathscr P$ by the pointwise sequence estimate. This avoids any assumption that $\mathscr P$ itself is closed.

## Moving-difference lemma

The shorter proof is valid on these inputs. Its stronger hypothesis is a uniform bound on the length of a covering list for $R_qe_N$ up to any given probability error, for $q=r_1/r_2$ with independent samples at size $L$. A separate list may be chosen for each $(N,L)$. The order is $\limsup_L\limsup_N$. For $e_N=R_{c_N}w$, $w\in W(R)$, first cover $R_{r_1}w$ by a fixed finite list in $W(R)$. Cover the inverse leg translates of each entry and finally apply $R_{c_N}$. Independence, invariance of the base and the fixed finite union bound suffice.

For a nonzero graph of $v-e_N$, remove the portion in the first $k_N$ fixed enumeration sections. With a fixed cutoff the removed indicator is dominated by a fixed finite sum of nonzero graph indicators. Positivity and escape for $U$ force its averaged norm to zero. A diagonal choice permits $k_N\to\infty$. The remaining indicator $G_N$ then meets every fixed finite list in measure $o(1)$, even for sections with unbounded enumeration indices, by truncating those indices first.

Let $\sigma$ be a subsequential weak limit of the spectral measures of $G_N$. If $\sigma(\mathscr P)>0$, finite-cell approximation to its restriction gives a fixed residue and slope partition for which
$$
 \liminf_L\int\sum_C\mathbb P_L(C)
       |\mathbb E_L(\xi(r)\mid C)|^2\,d\sigma(\xi)>0.
$$
Discarding cells of limiting mass zero changes this by $o_L(1)$. The experiment of choosing one retained cell according to its mass and drawing two independent conditional samples has density at most a fixed $D_0$ relative to independent samples, uniformly for all large $L$. If the retained masses are renormalized their sum tends to one. For a desired error $\epsilon$ use the original list hypothesis at error smaller than $\epsilon/D_0$. The largest atom of $q$ under the new law is $O(D_0/L)$ by conditioning in the independent experiment on $r_2$.

For fixed $L$ spectral testing gives the limit along the subsequence of $\mathbb E_q\langle U_qG_N,G_N\rangle$. A contribution outside the list error requires
$$
 U_qv(b)-v(b)=q^2 a_{j,N,L}(b)-e_N(b).
$$
If two distinct $q,t$ work at the same point and index, elimination gives
$$
 v(b)-e_N(b)=\frac{q^2U_tv(b)-t^2U_qv(b)}{q^2-t^2}.
$$
This is a finite list of **fixed** sections at each fixed $L$, since the times are positive, the sample is finite and $v$ is fixed. Its intersection with $G_N$ tends to zero. Elsewhere at most $J$ values of $q$ contribute, for a list of length $J$. The iterated upper bound is therefore $\epsilon$ after taking $N$ first, then $L$. This contradicts the spectral lower bound. Every limiting measure gives zero mass to $\mathscr P$, so the moving spectral estimate proves vanishing in norm of the averaged $G_N$. The inverse leg ratio has the same averaged norm by conjugation of the multiplier. Testing against arbitrary nonzero target graphs finishes the lemma.

## Consequences and limits

If one transported vector lies in $W=W(R)$, take that slot $i$ as reference and write $s=P_j/P_i$, $t=P_k/P_i$, $\epsilon=(1,1,-1)$. The transformed equation is
$$
 U_s(v_j-\epsilon_i\epsilon_j R_{1/s}v_i)
 +U_t(v_k-\epsilon_i\epsilon_k R_{1/t}v_i)=0.
$$
Indeed $\epsilon_i+\epsilon_j s^2+\epsilon_k t^2=0$. In the leg case choose $j$ to be the other leg, giving a fixed finite list in the first parenthesis to arbitrary accuracy. Escape against moving targets at $s/t$ applies. In the hypotenuse case use the moving-difference lemma at $s/t$ or its inverse. The changes of base point used to evaluate the parentheses preserve the error probabilities. Both parentheses must vanish outside a negligible event. This gives alignment and membership of all three vectors in $W$. The alternative with all labels outside $W$ is still open in this reduction. Escape separately to fixed lists does not exclude such three-term coincidences.

For monomial groups modulo constants with compact ambiguity, rationalization requires a no-atom hypothesis on rational labels. Finite torsion exponent almost everywhere supplies it. On a truncation bounding both denominators and the target torsion exponent by $K$, one can use the multiplier $(K!)^2$, clearing denominators and then killing torsion. The two omitted marginal probabilities are uniformly small. The independent array of Haar lifts $g_q$, with $g_1=1$, transforms by $g'_q=g_t^{-1}g_{tq}$. Given $g'_{1/t}$ for $t\ne1$, the other nonidentity entries are independent Haar choices. The action is genuine on this extension. Approximation by finitely many original sections passes the no-atom estimate to arbitrary lifted sections. On the finite orbit bundle, tightness passes to every lift by truncating orbit sizes. Escape downstairs excludes any positive tight portion upstairs by the same finite-list approximation. This makes the subspace intrinsic. An unrestricted torsion group requires a further argument.

Finally the tag assertion uses the counting measure on **orbits**. Each nonzero tag has finite multiplicity by square summability in the fibre. On pairs of leg ratios drawn in the same increasingly fine cell, the mean squared $R_{r/r'}$ displacement of each tag coordinate equals twice its mean cell variance. For base functions, vanishing of this quantity characterizes $\mathcal P(B)$ because on the orthogonal subspace the mean in each fixed positive cell tends to zero. At a retained finite stage avoid zero and atoms as boundary values. The expected number of orbits close to each such boundary is finite and tends to zero with the width, by square integrability and continuity from above. A boundary crossing otherwise costs a definite $L^2$ displacement. Thus the finite records of tags and rational relations are measurable on that base. Nested records of finite sets have compatible identifications by compactness, chosen measurably by finite completion tests.

I found no need to weaken the shorter lemma. It is important to retain its order of limits, the fixed length bound before varying $L$, and the hypotheses on the rationalized action.
