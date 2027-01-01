# Transport using finitely many return times

This note describes the Lean proof through §11 of the [simplified manuscript](../partition-simple.tex). It supersedes the [earlier approach via closures of isometry groups](transport-closure.md). The [transition argument](label-transitions.md) supplies the input. The checked conclusions are [anchored](Pythagorean/FrameBase.lean) and [paired](Pythagorean/FramePaired.lean). See [restart.md](restart.md) for the last complete Lean audit.

## The input and a common source

On an ergodic system $(X,\mu,T)$ with a smaller invariant sigma algebra, let $B_x$ be the set of labels of one type. Each label carries a nonzero vector in a separable Hilbert space $V$. In each typical fibre the multiset is locally finite away from zero. Write $U_q$ for the isometries of $V$ moving vectors under time $q\in D$. Every time map also preserves the integer relations among labels.

There is a probability law of links from $x$ to $y$, with the joint distribution of $(x,y)$ absolutely continuous relative to $\mu\otimes\mu$. A typical link gives a measurable bijection between label sets preserving all integer relations and the distances between every two time translates of labelled vectors. This last assertion follows by applying the two component contractions in opposite directions, simultaneously for every label and time. It only tests countably many identities.

Let $\pi(y)$ record the conditional state, the enumerated names and membership flags, and the vectors tested against a countable dense family. It is measurable for the smaller sigma algebra. Disintegrate the link law over $(x,\pi(y))$ and use Mathlib's representation of a kernel by a uniform random variable. Fubini fixes one seed for which the chosen link is valid almost surely and has the prescribed coordinates. Take a measurable conull subset of success. Absolute continuity gives it positive product measure. Hence there is a single $x_0$ with a positive set of target records on which this choice works. Equality of records suffices for transferring all the label data.

The time saturation of the positive set has full measure. Use the first return and time transport to extend these bijections to measurable frames $f_x:I\to B_x$, where $I=B_{x_0}$ is countable. Write $v_x(i)$ for the vector at $f_x(i)$. All frames have the same relations and the same distance table
\[
   d(U_q v_x(i),U_r v_x(j))\qquad(i,j\in I,\ q,r\in D).
\]
Here and below all countably many time identities hold simultaneously on an invariant conull set.

## Choosing two families

Let $G$ be the group of permutations of $I$ preserving the relations and the entire distance table. There are permutations $p(q,x)\in G$ obtained by pulling back the frame at $T_q x$ to the one at $x$. Thus
\[
 v_{T_q x}(i)=U_q v_x(p(q,x)i).
\]
The pullback convention gives $p(qt,x)=p(t,x)p(q,T_t x)$.

Choose a typical point $a$ whose profile $v_a\in V^I$ lies in the support of the profile law and whose time orbit visits every basic open set of positive measure. This follows from ergodicity and second countability. Write $v=v_a$. For each $i$ choose $\delta_i>0$ such that $d(v(i),v(j))<\delta_i$ forces equality. This same bound works at any image of $i$ by $G$ and in every typical frame, by equality of the distance tables.

Use the countable cover indexed by $(i,t)\in I\times D$. Its member consists of $f_x(i)$ on
\[
  d(v_x(i),v_{T_t a}(i)) < \delta_i/8.
\]
The support and orbit properties give coverage. For two specified members $(i_b,t_b)$, $b=1,2$, set $k_b=p(t_b,a)i_b$, so that $v_{T_{t_b}a}(i_b)=U_{t_b}v(k_b)$. Choose $\epsilon>0$ with $100\epsilon<\min_b \delta_{i_b}$.

## A bounded change of frame

The event $E$ on which $d(v_x(k_b),v(k_b))<\epsilon$ for both $b$ has positive probability. Finitely many translates cover more than half the measure. Write $F\subset D$ for a finite set such that $\bigcup_{r\in F} T_r^{-1} E$ has this property.

For every $s\in D$ there exist $r,r'\in F$ and $x$ with $T_r x,T_{r's}x\in E$, by intersection of two events of probability greater than one half. With $y=T_r x$ and $q=r'sr^{-1}$ put $g_s=p(q,y)$. The time rule and the two visits give
\[
 d(v(g_s k_b),U_{s^{-1} e_s}v(k_b))<2\epsilon,\qquad e_s=r(r')^{-1}\in FF^{-1}.
\]
Indeed $v_y(g_s k_b)$ is within $\epsilon$ of $U_{q^{-1}}v(k_b)$, while $v_y(k_b)$ is within $\epsilon$ of $v(k_b)$. Compare the two vectors inside the frame at $y$ and use the common distance table.

For a typical $x$, choose the first $t$ with $T_t x\in E$. Replace $f_x$ by $f'_x=f_x\circ p(t,x)g_{t^{-1}}$. Denote the new profiles and pullback permutations by $v'_x,p'(q,x)$. Then for $e(x)=e_{t^{-1}}$,
\[
 d(v'_x(k_b),U_{e(x)}v(k_b))<3\epsilon.
\]
To see this, the definition gives $v'_x(k_b)=U_{t^{-1}}v_{T_t x}(g_{t^{-1}}k_b)$. Apply the $2\epsilon$ bound within the frame at $T_t x$ and use its visit to $E$. The change of frame uses countably many choices. One can measure the resulting pullbacks coordinate by coordinate, by comparing names.

The adjusted pullback satisfies
\[
 d(v(p'(q,x) k_b), U_{q^{-1}e(T_qx)e(x)^{-1}}v(k_b))<6\epsilon .
\]
This follows by comparing $v'_x(p'(q,x) k_b)=U_{q^{-1}}v'_{T_q x}(k_b)$ with the same translation applied to $v'_x(k_b)$ and using the common distance table.

## An abelian quotient and finite error

Call $g\in G$ good if there exists a time $u$ with $d(v(g k_b),U_u v(k_b))<6\epsilon$ for both $b$. The inverse is good by the distance table. Let $L$ be the subgroup generated by these permutations, and let $J$ be the subgroup of $L$ fixing the two vectors $v(k_b)$. Fixing a vector allows permutation of the labels at that vector.

Each good $g$ normalizes $J$. For $h\in J$, $v(hg k_b)$ and $v(g k_b)$ are both within $6\epsilon$ of $U_u v(k_b)$, so they coincide by the gap at $g k_b$. The same holds for $g^{-1}$. Any two good elements $g,g'$ commute modulo $J$. The vectors at $gg' k_b$ and $g'g k_b$ are each within $12\epsilon$ of $U_{uu'}v(k_b)$ by the distance table and commutativity of time. Thus $L/J$ is abelian. It is countable since a coset is determined by the two image vectors.

Choose $\gamma(q)=g_q J$. For each $q,x$, the element $p'(q,x)g_q^{-1}$ takes both vectors within $8\epsilon$ of the corresponding time translates by $e(T_q x)e(x)^{-1}e_q^{-1}$. These times belong to a fixed finite set. Two such elements corresponding to the same time agree on both vectors, by the gap. Choosing one representative for each realized time gives the finite error set.

## The selected label group

Use all indices whose vectors are fixed by $J$. This subset is $L$-invariant by normality. It contains the preimages under $f'_x$ of the two requested labels on their respective events. For such a label let $j$ be its adjusted index. Its vector is within $\delta_{i_b}/8+3\epsilon$ of $U_{t_b e(x)^{-1}}v'_x(k_b)$. The same holds after any member of $J$ acts on $j$. Twice this bound is less than $\delta_{i_b}$, which is a valid gap at $j$ since it is a $G$-translate of $i_b$. This proves the claim.

Take the free abelian group on these selected indices modulo the common flat words. The action of $L$ descends since it preserves all the relations. Each generator has finite orbit under $J$ by finite multiplicity of its vector. Every integer word therefore has finite orbit. Nonzero classes have zero conditional mean by the exact matching identity. Choosing phase representatives for the classes gives multiplication and time laws up to constants on each fibre. These constants can be chosen measurably by conditional integration. This is the input required by [Lines.Transport](Pythagorean/LinePairCriterion.lean).

