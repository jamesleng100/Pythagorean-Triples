# Label types and transition operators

This is a guide to §9 and the beginning of §11 of the [simplified manuscript](../partition-simple.tex). The assumptions are the cyclic structure input, an ultrafilter refining the five limits, and a sated ergodic system. The [line lists](line-lists.md) and [crossing square](crossing-route.md) supply the input. The theorem statements are in Lean. The [restart note](restart.md) records the last complete audit.

## Which labels occur together

A common name is a normalized representative of a phase line that occurs with positive conditional probability in some position. For a base point and a common name the component decision is almost surely yes or no. A [tag](Pythagorean/CodeTag.lean) records the yes events in all orders of the three positions, modulo null sets in the component parameter. [CodeClassify](Pythagorean/CodeClassify.lean) shows that the tags needed on a conull set form a countable set.

Each realized tag has a single [component event](Pythagorean/CodeMembership.lean). To test a position, use the positive measure of base points witnessing that tag and the common marginal of each component. The two partners of a match witness the same tag in the other positions. The resulting event has [positive probability](Pythagorean/CodeEvents.lean), and exact membership on a typical [component](Pythagorean/CodePartition.lean) is equivalent to membership in that event. [Time translations](Pythagorean/CodeEquivariant.lean) preserve tags.

## Why counting is legitimate

Fix a realized type. Write $\rho$ for its component probability, $\zeta$ for base measure times counting on its labels, and $\eta$ for the weighted joining conditioned on that event. The base carries the smaller sigma algebra. The ambient space with all its Borel sets maps onto the base. Its counting lift also maps onto the base counting lift, which gives separability of $L^2(\zeta)$.

The [enumeration](Pythagorean/CountingLift.lean) counts each name at its first occurrence, even when the list has repetitions or rejected candidates. Each first-occurrence graph has finite mass, and the union of the graphs has full measure. [Fibrewise bijections](Pythagorean/CountingMap.lean) preserve the resulting measure. On a typical triple every prescribed name of the type in a single slot completes uniquely to a match. Thus the [three projections](Pythagorean/CountingMatches.lean) of the lifted law have marginal $\zeta$. The [first two labels together](Pythagorean/CountingBound.lean) have law bounded above by $\rho^{-1}(\zeta\otimes\zeta)$. For each first label, its partner is one term in the sum over all second labels. The unconditioned first two base points have product law.

## Changing rows

In a square, complete a labelled row along the three columns. The product of the three column products is constant. Dividing by the product on the chosen row leaves a constant product of the other two rows. Their independence forces each product to be constant. Thus the [remaining rows are matched](Pythagorean/CountingGrid.lean). Reversing the construction gives a [bijection](Pythagorean/CountingFollow.lean) between the possible initial rows. The [counting lift](Pythagorean/CountingRows.lean) of the matrix measure can be scaled by $\rho^{-1}$ directly, since no matches of this type occur on inactive rows.

Write $M$ for the first-to-second transition under the lifted $\eta$ and $K$ for the transition from position $i$ to position $j$ on a typical component of this type. Both are contractions, defined as an adjoint pullback followed in operator notation by a pullback. In concrete terms $Kf$ is the [conditional average](Pythagorean/TransitionFormula.lean) of $f$ at the unique partner. The proof tests on [finite sections](Pythagorean/TransitionSection.lean), so no global $L^1$ assumption on $f$ is needed.

Condition on the enlarged parameter of row $i$. Its names and their first-occurrence tests are known. The [two-column conditional law](Pythagorean/CrossDouble.lean) is a product, so the conditional expectation of the two tests on row $j$ is the product of the two partner averages. [Integrating one section at a time](Pythagorean/TransitionChange.lean) yields
\[
\langle u,Mv\rangle=\langle Ku,MKv\rangle .
\]
[Reversing the roles of the rows](Pythagorean/TransitionIdentity.lean) gives $M=K^*MK=KMK^*$.

## A finite inequality in place of spectral convergence

[TransitionRigidity](Pythagorean/TransitionRigidity.lean) puts $P=K^*K$, so $M=PMP$. If $e(x)=\|M(x-Px)\|$, then
\[
 e(x)\le e(Px),\qquad
 e(x)^2\le\|x-Px\|^2\le \|x\|^2-\|Px\|^2 .
\]
The first inequality follows from $\|My\|\le\|MPy\|$ with $y=x-Px$. The last uses $\langle x,Px\rangle=\|Kx\|^2\ge\|Px\|^2$. Induction now gives $n e(x)^2\le\|x\|^2$ for every natural $n$. Consequently $MP=PM=M$, $KM=MK$, and $\|KMx\|=\|Mx\|$. The [norm equality for a transition](Pythagorean/TransitionTest.lean) identifies $Mf$ on the output with $M(Kf)$ on the input almost surely.

## The first geometric consequence

Take the [Radon–Nikodym density](Pythagorean/TransitionDensity.lean) of the first two labels relative to $\zeta\otimes\zeta$. Almost every row has mass one and is bounded by $\rho^{-1}$, hence gives a nonzero $L^2$ vector. The [kernel formula](Pythagorean/TransitionKernel.lean) and a [countable family of tests](Pythagorean/TransitionRead.lean) give a strongly measurable representative $\psi$ with $Mf(x)=\langle\psi(x),f\rangle$ almost everywhere for each $f$. Testing along matches on a countable dense family yields $\psi(y_j)=K^*\psi(y_i)$. The [simultaneous version](Pythagorean/TransitionGeometry.lean) holds for every match of almost every triple in the given component. This supplies the metric data for the [transport argument](transport-route.md).

