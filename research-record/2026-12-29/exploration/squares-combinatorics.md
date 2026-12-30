# Three squares in progression via multiplicative recurrence

These notes give a finite density bound and restrictions on possible constructions. The full positive-density problem remains open in these arguments.

## A finite bound with four primitive triples

Let a probability space carry a measure preserving action of the multiplicative group of positive rationals. Write \(E_t=T_t^{-1}E\), \(a=\mu(E)\), and
\[
 d(t)=\mu(E\setminus E_t)=\tfrac12\mu(E\triangle E_t).
\]
Invariance gives \(d(1/t)=d(t)\) and \(d(st)\le d(s)+d(t)\).

**Triangle lemma.** If \(E\cap E_u\cap E_v\) is null, then
\[
 d(u),d(v),d(u/v)\ge 2a-1,\qquad d(uv)\le 2-3a.
\]
Indeed, the intersection of any two events in the triple has measure at most \(1-a\), proving the lower bounds. Put \(H=\mu(E_u\cap E_v\cap E_{uv})\). Then
\[
\begin{aligned}
 H+\mu(E_u\setminus E_v)
 &=\mu(E_u\cap E_{uv})+\mu(E_u\setminus(E_{uv}\cup E_v))\\
 &=\mu(E_v\cap E_{v^2})+\mu(E_u\setminus(E_{uv}\cup E_v))\\
 &\le 1-a.
\end{aligned}
\]
The second line translates one term by \(v/u\). Its two events are disjoint and both miss \(E_{uv}\), by the original hypothesis translated by \(v\). Therefore
\[
 \mu(E^c\cap E_{uv}^c)\ge \mu(E_u\cap E_v)-H\ge 2a-1.
\]
This gives the upper bound. With nonzero defect \(\eta=\mu(E\cap E_u\cap E_v)\), the same proof gives lower bounds \(2a-1-\eta\) and upper bound \(2-3a+2\eta\).

**Proposition.** The following four primitive triples in \((x,y,z)\) order, with \(x^2+y^2=2z^2\), force a solution by dilation if \(a>7/11\).
\[
 (1,7,5),\quad(31,49,41),\quad(17,31,25),\quad (41,113,85).
\]
After normalizing at \(7,31,31\) respectively, the first three yield the upper bound \(2-3a\) for \(d\) at each of
\[
 s=5/7^2,\qquad t=49\cdot41/31^2,\qquad r=17\cdot25/31^2.
\]
Since \(st/r=41/85\), the lower bound from the last triple gives \(2a-1\le 3(2-3a)\), as claimed. With defects \(\eta_i=\mu(E_{x_i}\cap E_{y_i}\cap E_{z_i})\), one has the quantitative inequality
\[
 11a-7\le 2\eta_1+2\eta_2+2\eta_3+\eta_4.
\]
These arguments work directly for upper density along any multiplicative Følner sequence, by taking a subsequence realizing the limsup and converging for the finitely many translates and intersections used. For rational dilations extend an integer set by zero to the positive rationals. The translated averages change by \(o(1)\) for each fixed rational, by the triangle inequality and the Følner condition for its numerator and denominator.

## Restrictions on IP and polynomial methods

Write \(R=\{(u,v)\in\mathbb Q_{>0}^2:u^2+v^2=2\}\). There is no multiplicative IP configuration of length two with both generators nontrivial in \(R\). Writing \(u^2=1+h,v^2=1-h\) and \(u'^2=1+k,v'^2=1-k\) gives
\[
 (uu')^2+(vv')^2=2(1+hk)\ne 2.
\]
This excludes even a triangle of successive differences with a fixed ordering and with the middle square normalized to 1. Varying the order or the normalization must be considered separately.

There is also no nonconstant one-parameter polynomial sequence in the multiplicative group hitting \(R\) infinitely often. Indeed the logarithms of its two coordinates are real polynomials. Along positive integers tending to infinity each would have to be bounded above, hence constant or tending to negative infinity. The sum of the two squared exponentials cannot then equal two infinitely often unless both are constant.

The same rigidity applies to a polynomial sequence with freely varying ordering and normalization, since there are finitely many such choices. For joint IP directions a finite-unions argument reduces freely varying orderings to a fixed ordering on a subconfiguration, provided each pair of coordinates and 1 give the required nonconstant progression for all finite products. Permuting the three entries and normalizing by one of them induces a group automorphism of the pair of ratios.

## A geometric restriction on repeated starts

In the directed graph on pairs \(p=(x,y)\) of positive rationals, put \(p\to q\) if \(q/p\in R\setminus\{(1,1)\}\) coordinatewise. In squared coordinates \(p=(X,Y)\), outgoing neighbours lie on the line \(U/X+V/Y=2\). Different starting vertices give distinct lines, so any two have at most one common outgoing neighbour. The product \(XY\) strictly decreases along every arrow by the arithmetic-geometric mean inequality. Together with the IP calculation this excludes triangles in the underlying graph.

At a fixed vertex 1 of the original hypergraph, the link on the other vertices is bipartite. A pair \(u,v\ne 1\) gives a progression with 1 in some position precisely when \((u^2-1)/(v^2-1)\in\{-1,2,1/2\}\). A proper two-colouring is the parity of
\[
 v_2(|u^2-1|)+{\bf1}_{u<1}.
\]
The degree of a vertex in this link is at most three.

## Distinguishing ordinary and multiplicative density

[Bloom's exposition of the ordinary-density construction](https://thomasbloom.org/notes/squares3ap.html) uses the prime supports of a primitive triple. Every primitive triple is odd and pairwise coprime. Indeed parity forces the endpoints to have equal parity and if both are even then so is the centre. An odd prime dividing any two divides the third. The outer terms have primes \(1,7\bmod 8\) since 2 is a quadratic residue there. The centre has primes \(1,5\bmod 8\) since minus one is a quadratic residue there. The construction discards multiples for certain primitive triples and uses atypical factorizations for others. Divisibility by any fixed integer holds with density one in a multiplicative Følner sequence, so this deletion cannot be transplanted directly.

## Recurrence using Pell units and prime supports

A second construction proves recurrence for some actions without a global pretentiousness hypothesis. For every odd prime \(L\), write
\[
 (1+\sqrt2)^L=y_L+z_L\sqrt2.
\]
Then \(1+y_L^2=2z_L^2\) with \(1<z_L<y_L\). Both entries are odd by the binomial theorem. Every prime \(q\mid y_L z_L\) satisfies \(q\equiv\pm1\pmod L\), and the prime supports of \(y_L z_L\) for distinct odd primes \(L\) are disjoint.

For the proof, work in the unit group of \(\mathbb F_q[\sqrt2]\), using the quadratic algebra even when it splits. Put \(w=(1+\sqrt2)/(1-\sqrt2)\). It has norm one and hence order dividing \(q-(2/q)\), by the norm-one group in the split and inert cases. Neither \(w=1\) nor \(w=-1\) is possible at odd \(q\). If \(q\mid y_L\), then \(w^L=-1\), so the order is \(2L\). If \(q\mid z_L\), then \(w^L=1\), so the order is \(L\). This proves both assertions.

**Consequence.** Let \(G_L\) be the subgroup generated by primes congruent to \(\pm1\pmod L\). More economically one can use only the primes dividing \(y_Lz_L\). Write \(P_L\) for conditional expectation onto the \(G_L\)-invariant sigma algebra. Then
\[
 \mu(E\cap E_{y_L}\cap E_{z_L})\ge
 \int (3P_L{\bf1}_E-2)_+\,d\mu.
\]
All three conditional probabilities coincide, so this follows from the union bound on their complements. In particular a sufficient criterion for recurrence at arbitrary positive density is \(\liminf_{L\ {\rm prime}}\|P_L{\bf1}_E-{\bf1}_E\|_2=0\). In that case the supremum of the intersection measures is \(a\).

For example, an action may be completely arbitrary on all primes \(q\equiv 7\bmod 8\) except the divisors of a selected infinite subsequence of \(y_Lz_L\), and trivial on all remaining primes. Such actions need not be pretentious on the primes \(1,7\bmod 8\). To see this, choose the subsequence \(L_j>2^j\). There are \(O(L_j/\log L_j)\) distinct prime divisors of \(y_{L_j}z_{L_j}\), each at least \(L_j-1\). Taking instead \(L_j>2^{j^2}\) ensures summability of the reciprocals over the union. On the remaining primes \(7\bmod8\) use independent uniform circle values for a single completely multiplicative phase. Almost surely its pretentious distance diverges even on those primes, for every Dirichlet character and real twist. Indeed the centered random series weighted by \(p^{-1-it}\) converges in the Sobolev space \(H^1\) on every compact \(t\)-interval by square summability of \((1+\log p)/p\), hence uniformly there. The untwisted sum of reciprocal primes in that residue class diverges. Circle rotation by this phase yields the claimed example. The pairwise disjoint supports alone cannot give the full theorem. One can prescribe the phase of \(y_L\) independently for each prime \(L\), for example making all of them \(-1\).

## Recurrence using Gaussian powers

There is another family with a fixed prime in the middle term. Write
\[
 X_M+iY_M=(1+i)(2+i)^{2M},\quad Z_M=5^M,
 \qquad M\ge 1.
\]
Then \((|X_M|,|Y_M|,Z_M)\) gives a nontrivial progression of squares. Both outer entries are odd. Neither is divisible by 5, since divisibility of one would force the other by the norm equation, and \(2-i\) does not divide the displayed Gaussian product. For \(q\mid X_MY_M\), consider \(w=(2+i)/(2-i)\) in the norm-one group of \(\mathbb F_q[i]\). The quotient \((X_M+iY_M)/(X_M-iY_M)\) is \(\pm1\), so \(w^{2M}=\pm i\) has order 4. Consequently
\[
 v_2(\operatorname{ord}(w))=3+v_2(M).
\]
The order divides \(q-(-1/q)\). Thus for \(2^j\mid M\), every outer prime is congruent to \(\pm1\bmod 2^{j+3}\). The sets of possible outer primes at distinct exact values of \(v_2(M)\) are disjoint.

**Consequence.** Let \(H_j\) be generated by primes \(\pm1\bmod 2^{j+3}\), and write \(P_j\) for conditional expectation on its invariant factor. If \(\mu\{P_j{\bf1}_E>2/3\}>0\) for any \(j\), recurrence follows. Indeed there is a positive-measure set \(B=\{P_j{\bf1}_E>2/3+\epsilon\}\) for some \(\epsilon>0\). Poincaré recurrence for \(T_{5^{2^j}}\) gives some multiple \(M>0\) of \(2^j\) with \(\mu(B\cap T_{5^M}^{-1}B)>0\). On the intersection the three conditional probabilities for the Gaussian triple are \(P_j{\bf1}_E,P_j{\bf1}_E,T_{5^M}P_j{\bf1}_E\), all greater than \(2/3+\epsilon\). The conditional union bound proves the assertion. In particular this works for any positive-measure event measurable with respect to the increasing join of these invariant factors. This condition permits arbitrary action on a positive-density subset of the real split primes, such as those congruent to \(7\bmod16\), while allowing arbitrary action by 5 as well.

## A finite certificate for multiplicative signs

The accompanying Python verifier torsion-agent-signs.py proves recurrence for every homomorphism from the positive rationals to the sign group, considered as a rotation action. It checks 38 explicit triples involving 23 primes. It tries all assignments of signs to these primes, pruning a branch as soon as a fully assigned triple has equal signs. Therefore every such homomorphism makes some triple monochromatic, and dilation puts that triple in any prescribed nonempty fibre. This test neither deals with arbitrary two-colourings nor gives an estimate for arbitrary actions.

## Exact additive identities must extend to the diagonal

The next finite result addresses a potential algebraic obstruction to recurrence. It is independent of the preceding density bound. The proof includes an exact integer certificate, generated and checked by the accompanying Python program torsion-agent-diagonal.py.

**Theorem.** Let \(D=\mathbb Q_{>0}\), let \(A\) be any abelian group, and let \(F,G,H:D\to A\) be arbitrary functions. Suppose
\[
 F(x)+G(y)+H(z)=0
 \quad\text{for every nonconstant ordered solution }x^2+y^2=2z^2.
\]
Then
\[
 F(r)+G(r)+H(r)=0\quad\text{for every }r\in D.
\]
There are no continuity, multiplicativity or measurability assumptions. Both orders of the outer terms are included in the hypothesis. Subtracting a constant from \(H\) allows an arbitrary fixed right hand side.

**Certificate.** For a set of ordered triples \(e=(x_e,y_e,z_e)\) with \(0<x_e<z_e<y_e\) and \(x_e^2+y_e^2=2z_e^2\), there are integers \(c_e\) satisfying
\[
 \sum_e c_e\bigl([x_e]+[y_e]\bigr)=2d[t],\qquad
 \sum_e c_e[z_e]=d[t]
\]
in the free abelian group on the positive integers, first for \((t,d)=(41,23)\) using 308 triples and then for \((t,d)=(281,74)\) using 333 triples. The program constructs these lists and verifies both vector equalities and every quadratic equation solely by integer arithmetic after construction. The search uses pairs of triples having a common centre, eliminating differences of their formal endpoint sums by rational row reduction. To finish, it expresses an endpoint sum minus \(2[t]\) for a triple centred at \(t\) by those differences and clears denominators. No claim of minimality is needed.

**Proof.** Fix \(r\in D\). Multiply every entry of a certificate by \(r/t\), replacing \(t\) by \(r\) in both vector identities. Let \(K=F-G\). Swapping the endpoints of each triple shows \(K(x_e)=K(y_e)\), after this scaling. Thus \(K\) is constant on each connected component of the graph with edges \(x_e y_e\). Summing the first vector identity over any component and dividing the resulting integer equality by two, the sum of the \(c_e\) on that component is \(d\) if the component contains \(r\), and zero otherwise. Consequently \(\sum_e c_e K(x_e)=d K(r)\), with no division in \(A\). Summing the given functional equations with the weights \(c_e\) now gives
\[
 0=dK(r)+2dG(r)+dH(r)=d\bigl(F(r)+G(r)+H(r)\bigr).
\]
The coprime multipliers 23 and 74 prove the assertion.

For example, an identity \(f(x)+f(y)-2f(z)=\beta\) on all nonconstant triples necessarily has \(\beta=0\). More generally, every exact product identity for three separate circle phases extends to the diagonal, by using the group law of the circle.

The use of signed weights is essential. Positive weights could never yield the point mass at a diagonal triple from nonconstant triples in this manner. Thus this result controls exact additive identities, but gives no conclusion for the pointwise product of three possibly vanishing indicators. It also leaves open a hypothesis on only a positive-density set of parameter pairs.
