# Finding the exact lines measurably

This is a guide to the weighted joining argument in §8 of
[the simplified paper](../partition-simple.tex). See the [work log](work-log.md)
for the status of each check. The input from §7 is described in
[the crossing note](crossing-route.md).

## What counts as the same line

A phase is a circle-valued function on a probability space. Its line is
unchanged by a constant rotation or a change on a null set.
[CodeLine](Pythagorean/CodeLine.lean) normalizes its first nonzero
coefficient against a fixed dense list of continuous probes to be positive
real. At each level of accuracy choose the first probe within a prescribed
summable error in $L^1$. The sequence of choices is a name in
$\mathbb N^{\mathbb N}$. It decodes to the normalized phase almost
everywhere. A valid name is uniquely determined by the line and the
measure.

For an ordered triple of positions, a legal tuple consists of three valid
names whose decoded phases have constant product almost everywhere for
the conditional law. [CodePartner](Pythagorean/CodePartner.lean) shows that
specifying the first line determines the whole tuple. Distinct first lines
are orthogonal. Thus a ball of radius $1/2$ about any probe contains the
first vector of at most one legal tuple. Applying the injective Borel
image theorem separately for each ball gives a countable list, possibly
with repetitions and invalid entries. [CodeJoining](Pythagorean/CodeJoining.lean)
makes the list measurable over the enlarged base.

## How two draws give a statement about one

Fix the original base at one position. [CodeSample](Pythagorean/CodeSample.lean)
uses a square first within one ergodic component. Reversing the two draws
makes the inner kernel independent of the component. Stationarity then
allows the outer component to be integrated out. This step only needs a
measurable test of the two parameters, even though its proof used a
square that depended on the component.

Take the first occurrence of each legal tuple. Write $e_n$ for its first
vector and $P$ for the projection onto the closed span of these vectors.
The test in [CodeWeak](Pythagorean/CodeWeak.lean) is the scalar identity

$$
\langle w,u\rangle
=\sum_n\langle e_n,u\rangle\langle w,e_n\rangle
$$

for generating vectors $u$ of the first draw and $w$ of the second.
It follows from the crossing argument applied to $u-Pu$.
[CodeField](Pythagorean/CodeField.lean) supplies jointly measurable
representatives of a countable family of generators. For a typical first
draw its own generators can be approximated by corresponding generators
of admissible second draws, by separability. The diagonal identity gives
$u=Pu$. [CodeSpan](Pythagorean/CodeSpan.lean) formulates the conclusion as
the vanishing of the part of the active space orthogonal to every exact line.

## Why the original base has one list for all positions

A name occurs if the conditional probability of seeing it is positive
in some position. Two names that occur can be drawn simultaneously by
independent sampling. Their lines must therefore coincide or be orthogonal.
To see that this accounts for the names that are actually sampled, choose
a probe ball containing the sampled vector. There are only countably many
balls, so almost surely any ball hit by this draw has positive hitting
probability. For a typical first draw, an independent draw that hits
the same ball must have the very same name there, by separation.
[CodeCommon](Pythagorean/CodeCommon.lean) applies this to all available
names at once. [CodeList](Pythagorean/CodeList.lean) uses the same
one-name-per-ball selection on the original base. This avoids a separate
topology on a space of rank-one projections.

