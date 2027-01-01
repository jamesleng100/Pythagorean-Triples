# The crossing argument

The source is [Sections 7–8 of the simplified manuscript](../partition-simple.tex). See [the restart note](restart.md) for the last complete build. The shorter operator argument in the second half of this note [passed its Lean check](https://github.com/jamesleng100/Pythagorean-Triples/actions/runs/53105098689). The passage to a common list measurable over all sampled laws is a further step.

## Constructing the square

At an ergodic component of the joining, the old parameter field can contain every subset of a null set which has full component measure. Direct restriction could therefore reveal all the coordinates. We use [the fixed events of the old kernel](Pythagorean/ComponentBase.lean). The [recovery identity](Pythagorean/ComponentRecover.lean) shows that the conditional law for this base is the original kernel almost everywhere on almost every component.

For [relative closure](Pythagorean/ComponentClosed.lean) it is enough to prove the assertion for the countably many centred indicators of a determining algebra. The square estimate gives a nonnegative integrated cost tending to zero. [Fatou's lemma](Pythagorean/ComponentFatou.lean) produces a refining filter on each component for each test. This suffices because a finite approximation valid on the original filter remains valid on every refinement. [Component ergodicity](Pythagorean/ComponentErgodic.lean) uses the first ratio average.

The [component extensions](Pythagorean/ComponentJoining.lean) permit either revealing or withholding an entire additional row. [Successive conditioning](Pythagorean/FibreCondition.lean) transfers an identity over the enlarged parameter with extra countably generated information to an identity on an individual fibre. Applying this to the sating identities gives the [two-column projection](Pythagorean/CrossFibre.lean) with or without a further row.

For the converse formula suppose the conditional law of the row given two columns depends only on the two shared cells. A function of the columns centred over these cells stays centred given the row. To see this, split a row indicator into its expectation given the cells and its residual. The first term pairs to zero by centring. The residual pairs to zero by the assumed projection law. Multiplying the original function by an indicator on the other column allows [the reversal](Pythagorean/CrossReverse.lean) to keep that column visible. Together with independence of the columns this gives [the product of their respective conditional laws](Pythagorean/CrossBayes.lean) given the row.

## A route using products of compact operators

Use the layout

$$
\begin{array}{c|cc}
 z & c & d\\ \hline
 x & a & b\\
 y & e & f
\end{array}
$$

and the notation $F_x:b\to a$, $G_y:f\to e$, $K_c:e\to a$, $N_d:f\to b$ for the four contractions between complex $L^2$ spaces. Suppose

$$
 F_x N_d=K_cG_y,\qquad F_x^* K_c=N_dG_y^*.
$$

Assume also that given $z$ the pairs $(x,y)$ and $(c,d)$ are independent, each single marginal is fixed, and the unconditional laws of the two pairs are products. In particular each triple out of the four entries has product law.

As in the manuscript take the intersections of the row-active and column-active spaces. Each edge and its adjoint maps intersections to intersections, and their essential range spans fill their target spaces there. Work on these intersections for the next three steps.

1. **Constant squares.** The identities give $F_x F_x^* K_c=K_c G_yG_y^*$ for independent $x,c,y$. Varying $x$ shows $F_x F_x^*$ is constant on the ranges of almost all $K_c$, hence on the intersection. Write $P$ for this square and $R$ for $K_cK_c^*$. All eight squares are constant by the same argument and have zero kernel by the range property.

2. **Commutation across directions.** Write $M=F_x F_{x'}^*$ and $H=K_c K_{c'}^*$. Given $z$, take two independent draws of each pair and take the two pairs independently of one another. Each of the four combinations satisfies both identities. Thus

$$
 M K_c=F_x N_d G_{y'}^*=K_c G_y G_{y'}^*,\qquad
 G_y G_{y'}^*K_{c'}^*=K_{c'}^*M .
$$

Consequently $M H=H M$ for independent $x,x',c,c'$. Taking the two column draws equal also gives commutation with $R$, and taking the row draws equal gives commutation with $P$ in the other direction.

3. **Commutation in the same direction.** Instead condition on $(d,y)$ and take two independent draws of $(x,c)$ and $(x',c')$ given this pair. Triple independence gives the correct product marginals for $(x,x')$ and separately for $(c,c')$. We get the identity

$$
 M R=F_x F_{x'}^* K_{c'} K_{c'}^*
    =K_c G_y G_y^* K_{c'}^*=P H .
$$

An independent $M_2$ commutes with $R$ and $H$ by step 2, and with $P$ since both squares of $F$ are constant. It follows that $[M,M_2]R=0$. The range of $R$ is dense. Exchanging directions gives the other commutation assertion.

4. **Compact averages.** Average $F_x$ against an $L^2$ weight $w(x)$. Before compression to the intersections the kernel of this operator is the conditional expectation of $w(x)$ given $(a,b)$, up to the convention for conjugation. The pair has product law, so this is an $L^2$ kernel. Approximation by finite sums of product tests gives compactness. Products of two such averages, with the second adjointed, therefore form a commuting family of compact operators closed under adjoints, including the other direction. The family has zero common kernel by the range property. A simultaneous eigenbasis for the averaged products then diagonalizes almost every pointwise product by varying the weights and using separability.

5. **One eigenvector at a time.** If $u$ is a common unit eigenvector at $a$, then $F_x^*u$ lies on a fixed line as $x$ varies. Indeed for a typical fixed $x_0$, $F_{x_0} F_x^*u$ lies on the line through $u$ and $F_{x_0}$ is injective. Its adjoint applied to $u$ has fixed positive norm. Thus $F_x^*u=\alpha\chi(x)v$ and $K_c^*u=\beta\psi(c)w$ for unit vectors $v,w$, positive constants $\alpha,\beta$ and phases $\chi,\psi$. The adjoint of the first rectangle identity shows $N_d^*v$ and $G_y^*w$ are proportional. They are nonzero and $d,y$ are independent. Hence they lie on one fixed line. Their norms are constant by step 1. Taking a common unit representative gives phases $\tau,\theta$ with

$$
 \chi(x)\tau(d)=\psi(c)\theta(y).
$$

The two ratios $\chi(x)/\theta(y)$ and $\psi(c)/\tau(d)$ agree and are conditionally independent given $z$. They equal a phase $h(z)$ which is exact for both laws at $z$.

6. **Spanning.** Restricted row contractions span the intersection at $x$ by the projection identities in the manuscript. Expanding just the $a$ test in the common eigenbasis shows that the resulting $\chi$ and their conjugates span this intersection. For any other test $g(y)$,

$$
 \mathbb E(\chi(x)g(y)\mid z)=h(z)\mathbb E(\theta(y)g(y)).
$$

Here $y,z$ are independent. The corresponding identity for the conjugates and the spanning assertion for column contractions give the result at $z$. This argument avoids polar decomposition, topological supports of random unitaries, and a separate compact-group diagonalization.

## The interface to the sampled laws

[CrossRectangle](Pythagorean/CrossRectangle.lean) computes the Markov operator between opposite corners of a rectangle by conditioning first on the omitted row and column. The centred residual along a two-edge path stays centred by the extra-row and two-column projection identities. Reversing the opposite path gives the two equalities used above.

[CrossBlock](Pythagorean/CrossBlock.lean) only needs indicator weights. For the compactness argument write $k$ for the indicator of the event in the joint law and take a finite orthogonal family $v$ of norms at most one. The independent pair of coordinates gives a tensor product isometry there. Subtract the sum of the tensors $T v \otimes \overline v$ from $k$. Expanding the nonnegative squared norm bounds the sum of $\|T v\|^2$ by $\|k\|^2$. A family with sum near the supremum gives a finite-dimensional approximation to $T$.

[CrossExchange](Pythagorean/CrossExchange.lean) exchanges the parameter and the input test on the same triple. If $F_x^*u=\chi(x)v$, the adjoint of the operator from the $x$ space to the $a$ space averaged on an event in $b$ takes $u$ to a scalar multiple of $\chi$. Test against each event in $x$ to obtain this identity. This gives [spanning at the adjacent cell](Pythagorean/CrossSpan.lean). The passage to the [shared cell](Pythagorean/CrossFinish.lean) uses independence of $y,z$ to factor the coefficient of every event average.

For [a second independent draw](Pythagorean/CrossEliminate.lean), let $B$ be the set of vectors perpendicular to almost every sampled active space. A countable dense subset of $B$ works on a single conull set, hence every vector in $B$ is perpendicular to each of those spaces. For almost every first draw, the part of its active space orthogonal to its exact lines belongs to $B$ by commutation and the spanning assertion at a crossing. This part must vanish. The argument takes place in the one fixed Hilbert space over the shared state.

