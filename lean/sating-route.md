# Sating the weighted joining

The [sating construction](Pythagorean/SatingExists.lean) and the [one-phase reduction](Pythagorean/SatingCriterion.lean) compiled in [the build at 4e880472](https://github.com/jamesleng100/Pythagorean-Triples/actions/runs/53096754885). That run stopped on other modules. See [the latest full audit](restart.md) and [work log](work-log.md) for the verification status of the later steps.

## The extension

Fix an ultrafilter $P$ refining the five successive limits. An [object](Pythagorean/SatingObject.lean) consists of an ergodic action and an invariant base $U$ closed under finite relative approximation along the second leg. A map from a larger system to a smaller one preserves the measure, intertwines the transformations, maps the bases, and preserves the conditional law of the old state given the new base.

For an object $Y$ take the weighted joining $J(Y)$ and the least relatively closed enlargement $Q$ of the three copies of $U$. The [fields](Pythagorean/SatingFields.lean) include $Q$ alone, each pair of full coordinates with or without $Q$, and each singleton with or without $Q$. Repeated indices give the singletons. This slightly larger finite collection avoids having to derive the individual sating identities from one another.

The energy of a test is the squared norm of its conditional expectation. On extension it increases by exactly the [squared distance between the projections](Pythagorean/SatingProjection.lean). The [schedule](Pythagorean/SatingTower.lean) revisits each test from each finite stage with errors tending to zero. At each visit choose an extension approaching the supremum of the energy over the current extensions. Consequently no further extension of the inverse limit can improve the energy of a scheduled test.

## The inverse limit

The [path law](Pythagorean/SatingPathLaw.lean) is obtained by compactness using the laws of pairs of adjacent coordinates. This retains the graph of each factor map, even for a merely measurable map. Continuity is only needed for the projections of the product space. The compatibility conditions hold almost surely. [Uniqueness](Pythagorean/SatingUnique.lean) gives invariance, and the [first-leg projection](Pythagorean/SatingErgodic.lean) gives ergodicity by testing invariant events against the finite stages.

[The limit base](Pythagorean/SatingBase.lean) starts with the join of the finite-stage bases. [Preservation under enlargement](Pythagorean/LawPreservation.lean) allows us to close it while retaining every old conditional law. On the joining, a continuous linear functional that vanishes on all finite-stage tests vanishes everywhere by [density](Pythagorean/SatingDensity.lean). Thus the projection identities hold for every old $L^2$ test.

## The remaining phase problem

For each bounded centred middle test that survives, it is enough to produce one phase occurring in a square list whose factor together with the base detects the test. [Separability](Pythagorean/SatingTests.lean) then supplies a simultaneous countable collection. The phase and its label group may depend on the test.

[LinePairCriterion](Pythagorean/LinePairCriterion.lean) and [LineProjectionCriterion](Pythagorean/LineProjectionCriterion.lean) implement two further reductions. The first seeks a pair of transported lines retaining a correlation against an arbitrary third test. The second states the correlation on the limiting joining. [Weak testing](Pythagorean/WeakTesting.lean) extracts a fixed third label, while [relative mixing](Pythagorean/LineEscape.lean) makes the collisions of nonzero labels sparse. These arguments still need the dynamical construction of the lines and their transport, and the arithmetic implication assumes [cyclic structure](Pythagorean/CubeStructure.lean).

