# Lean formalization of partition regularity

**In progress.** The goal is [`Pythagorean.PartitionRegular`](Pythagorean/Basic.lean). The arbitrary-colour theorem has no unconditional proof in this directory yet. The associated manuscript is the [simplified finite-colour draft](../partition-simple.tex).

The [complete build and dependency audit at bb04ad80](https://github.com/jamesleng100/Pythagorean-Triples/actions/runs/53138265888) checked 9,241 theorem declarations, including generated lemmas. The most advanced combined implication at this checkpoint is [partitionRegular_of_inverse](Pythagorean/FHConclusion.lean). Its hypothesis and the Frantzikinakis–Host statements are printed by [Check.lean](Check.lean).

## Current work

The main result now follows from one explicit [rank-one inverse hypothesis](Pythagorean/HKInverse.lean) for **additive** prime cycles. [FrantzikinakisHost.lean](Pythagorean/FrantzikinakisHost.lean) states the two-component theorem for arbitrary lengths, the common-kernel theorem on prime cycles and the three-component theorem for probability laws. The U² cases are unconditional. The [proof for a fixed pair of parameters](fixed-parameters.md) selects the period and complexity before either length is known. The [maximal estimate](Pythagorean/FHMaximal.lean) bounds the error for every prefix of every sufficiently large prime cycle by one integrable function.

[Theorem 2.5](Pythagorean/FHAperiodic.lean) gives vanishing interval norms for aperiodic multiplicative functions. The [converse and interval upgrade](Pythagorean/FHUniformity.lean) identify the same obstruction at order two and every fixed higher order. The [finite inverse statement](Pythagorean/FHAperiodic.lean) uses a single common difference for all sufficiently long intervals.

[FHConclusion](Pythagorean/FHConclusion.lean) supplies the missing cyclic structure estimate to [the previous reduction](Pythagorean/CyclicOnly.lean). The [proof guide](host-kra-route.md) explains the dilation argument, the use of Kátai’s criterion, the different cycle lengths and the exact dependency on the inverse theorem.

The [module formulation](Pythagorean/HKModule.lean) and [finite testing formulation](Pythagorean/HKFiniteIff.lean) are equivalent to the additive hypothesis, which remains unproved in Lean. [CheckFH.lean](CheckFH.lean) checks the structure statements independently of the Pythagorean application. The [external library pilot](shift-route.md) remains paused. See [the restart note](restart.md) for the checked milestones and [the latest workflow](https://github.com/jamesleng100/Pythagorean-Triples/actions/workflows/lean.yml?query=branch%3Alean-formalization) for any changes since that checkpoint.

## How to read the project

The internal statement quantifies over every `r : ℕ` and every colouring `ℕ → Fin r`. The solution must have all three entries strictly positive. [Statement.lean](Pythagorean/Statement.lean) gives the version with domain `ℕ+` and an arbitrary finite palette.

| Mathematical step | Source |
| --- | --- |
| Arithmetic, scaling, and parametrization in both directions | [Basic](Pythagorean/Basic.lean) |
| Denominator clearing and the compact shift of avoiding colourings | [Compactness](Pythagorean/Compactness.lean) |
| A common invariant probability and a jointly ergodic one | [Invariant](Pythagorean/Invariant.lean), [Ergodic](Pythagorean/Ergodic.lean) |
| Correspondence for arbitrary actions and compact ergodic actions | [Action](Pythagorean/Action.lean), [Correspondence](Pythagorean/Correspondence.lean), [ErgodicCorrespondence](Pythagorean/ErgodicCorrespondence.lean) |
| Limits of weighted shape laws, fixed marginals and tests on one coordinate | [Weak](Pythagorean/Weak.lean), [Weights](Pythagorean/Weights.lean), [Setwise](Pythagorean/Setwise.lean), [Slot](Pythagorean/Slot.lean), [Averages](Pythagorean/Averages.lean) |
| Closed phase identities, ordering the phases and cancelling common twists | [Support](Pythagorean/Support.lean), [Transport](Pythagorean/Transport.lean) |
| Conditional projections and energy on a reference rectangle | [Projection](Pythagorean/Projection.lean), [Error](Pythagorean/Error.lean), [Energy](Pythagorean/Energy.lean), [BlockEnergy](Pythagorean/BlockEnergy.lean) |
| Choosing a positive rectangle and proving positivity | [Palette](Pythagorean/Palette.lean), [Geometry](Pythagorean/Geometry.lean), [ReferenceCell](Pythagorean/ReferenceCell.lean), [Reference](Pythagorean/Reference.lean), [Diagonal](Pythagorean/Diagonal.lean) |
| Model criterion for every tolerance | [Models](Pythagorean/Models.lean), [Approximation](Pythagorean/Approximation.lean), [Lists](Pythagorean/Lists.lean) |
| Transfer from ordinary triangles and bounded tests | [Triangles](Pythagorean/Triangles.lean), [SquareMixing](Pythagorean/SquareMixing.lean), [Ordinary](Pythagorean/Ordinary.lean) |
| Relative sampling, equivariance and agreement on the common factor | [Copy](Pythagorean/Copy.lean), [CopyAction](Pythagorean/CopyAction.lean), [Fibres](Pythagorean/Fibres.lean) |
| Ordering all the lists, repairing almost-everywhere identities, and cancelling twists | [Orders](Pythagorean/Orders.lean), [Strictify](Pythagorean/Strictify.lean), [Synchronize](Pythagorean/Synchronize.lean) |
| Transfer of the two conditional laws to the enlarged space | [RestrictedCopy](Pythagorean/RestrictedCopy.lean), [CopyMixing](Pythagorean/CopyMixing.lean), [CopyStable](Pythagorean/CopyStable.lean) |
| Building the model from a square-list extension | [CopyCriterion](Pythagorean/CopyCriterion.lean), [SquareCriterion](Pythagorean/SquareCriterion.lean), [Inverse](Pythagorean/Inverse.lean) |

| Further reductions | Source |
| --- | --- |
| A compact code for a finite palette on an arbitrary base | [BaseCode](Pythagorean/BaseCode.lean), [BaseLists](Pythagorean/BaseLists.lean) |
| Weighted projection and independence of the first base | [JointDiffuse](Pythagorean/JointDiffuse.lean), [LawProjection](Pythagorean/LawProjection.lean), [JointFirst](Pythagorean/JointFirst.lean) |
| Relative squares, finite approximations and vanishing tensors | [SquareSlices](Pythagorean/SquareSlices.lean), [SquareApproximation](Pythagorean/SquareApproximation.lean), [SquareAnnihilation](Pythagorean/SquareAnnihilation.lean) |
| Preservation under relative closure and all six ordered pair estimates | [LawPreservation](Pythagorean/LawPreservation.lean), [LawRatios](Pythagorean/LawRatios.lean), [LawJoining](Pythagorean/LawJoining.lean) |
| From a pair of lines to the partition conclusion | [LineProjectionCriterion](Pythagorean/LineProjectionCriterion.lean), [LineSignal](Pythagorean/LineSignal.lean), [LineEscape](Pythagorean/LineEscape.lean) |
| Component laws and the crossing square | [ComponentJoining](Pythagorean/ComponentJoining.lean), [CrossFibre](Pythagorean/CrossFibre.lean), [CrossSquare](Pythagorean/CrossSquare.lean), [notes](crossing-route.md) |
| Sated systems and detection by one phase | [SatingExists](Pythagorean/SatingExists.lean), [SatingCriterion](Pythagorean/SatingCriterion.lean) |
| Towers of extensions and tests for simultaneous maximization | [SatingObject](Pythagorean/SatingObject.lean), [SatingTower](Pythagorean/SatingTower.lean), [SatingProjection](Pythagorean/SatingProjection.lean) |
| Joint character estimates under resampling, first-ratio translations and compact rotations | [JointCancellation](Pythagorean/JointCancellation.lean), [JointHaar](Pythagorean/JointHaar.lean), [JointStrong](Pythagorean/JointStrong.lean), [JointRotationTest](Pythagorean/JointRotationTest.lean) |
| Twisted averages in a real Hilbert space and absolute correlations | [TwistedAction](Pythagorean/TwistedAction.lean), [TwistedEnergy](Pythagorean/TwistedEnergy.lean), [JointNoiseLimit](Pythagorean/JointNoiseLimit.lean) |
| Least invariant factor closed under relative finite approximation | [ApproximateSets](Pythagorean/ApproximateSets.lean), [Least](Pythagorean/Least.lean), [Separation](Pythagorean/Separation.lean) |
| Independence of the first coordinate from estimates on the opposite pair | [Gram](Pythagorean/Gram.lean), [Orthogonal](Pythagorean/Orthogonal.lean), [Opposite](Pythagorean/Opposite.lean), [Independence](Pythagorean/Independence.lean) |
| Equivariant enumeration of measurable finite families of labels | [FiniteFamily](Pythagorean/FiniteFamily.lean), [Enumerate](Pythagorean/Enumerate.lean), [ExtractList](Pythagorean/ExtractList.lean) |
| From normalized rational orbits to square lists of integral phases | [IntegralOrbit](Pythagorean/IntegralOrbit.lean), [Normalized](Pythagorean/Normalized.lean), [FiniteErrors](Pythagorean/FiniteErrors.lean), [Hull](Pythagorean/Hull.lean) |
| Phase products and arithmetic constraints on the surviving modes | [PhaseLaw](Pythagorean/PhaseLaw.lean), [GraphProduct](Pythagorean/GraphProduct.lean), [LabelOrthogonal](Pythagorean/LabelOrthogonal.lean), [GraphSignal](Pythagorean/GraphSignal.lean) |
| Two-term relations, prime reduction and simultaneous stabilizers | [Escape](Pythagorean/Escape.lean), [PrimeReduction](Pythagorean/PrimeReduction.lean), [Stabilizer](Pythagorean/Stabilizer.lean) |
| From a representation and arithmetic hypotheses to the finite-colour conclusion | [Detection](Pythagorean/Detection.lean), [KernelProblem](Pythagorean/KernelProblem.lean), [Representation](Pythagorean/Representation.lean), [LabelExtension](Pythagorean/LabelExtension.lean) |

| Arithmetic reduction | Source |
| --- | --- |
| Rationalization and removal of torsion in the cyclic subgroup | [Cyclic](Pythagorean/Cyclic.lean), [Rationalize](Pythagorean/Rationalize.lean), [CyclicHull](Pythagorean/CyclicHull.lean) |
| Reduction to finite central kernel image and one chosen lift | [CentralSystem](Pythagorean/CentralSystem.lean), [CentralProblem](Pythagorean/CentralProblem.lean), [OrbitDescent](Pythagorean/OrbitDescent.lean) |
| Reduction of the prime case by nilpotent differences | [Primary](Pythagorean/Primary.lean), [PrimeActive](Pythagorean/PrimeActive.lean), [PrimaryReduction](Pythagorean/PrimaryReduction.lean) |
| From commuting operators to actions over fields | [Intertwiner](Pythagorean/Intertwiner.lean), [PairModule](Pythagorean/PairModule.lean), [OperatorRestriction](Pythagorean/OperatorRestriction.lean), [OperatorLift](Pythagorean/OperatorLift.lean) |
| The resulting conditional theorem | [FieldCriterion](Pythagorean/FieldCriterion.lean) |

| Projective actions and compact tests | Source |
| --- | --- |
| Disjoint recovery pairs, random sampling and small rank | [Matching](Pythagorean/Matching.lean), [SmallSample](Pythagorean/SmallSample.lean), [LocalRank](Pythagorean/LocalRank.lean) |
| Lower rank and the projective exclusion argument | [LargeRank](Pythagorean/LargeRank.lean), [DimensionComparison](Pythagorean/DimensionComparison.lean), [ProjectiveExclusion](Pythagorean/ProjectiveExclusion.lean) |
| The scalar quotient and extension to an infinite field | [ProjectiveQuotient](Pythagorean/ProjectiveQuotient.lean), [ScalarExtension](Pythagorean/ScalarExtension.lean), [ModelFinite](Pythagorean/ModelFinite.lean) |
| A simple quotient detecting a nontrivial commutator | [SimpleImage](Pythagorean/SimpleImage.lean), [SchurScalars](Pythagorean/SchurScalars.lean), [DifferenceSum](Pythagorean/DifferenceSum.lean), [ImageCorrection](Pythagorean/ImageCorrection.lean) |
| The corrections and the partition implication | [LinearPatch](Pythagorean/LinearPatch.lean), [ProjectiveCases](Pythagorean/ProjectiveCases.lean), [QuotientCriterion](Pythagorean/QuotientCriterion.lean) |
| Compact rotations and the first-ratio translation test | [CompactApproach](Pythagorean/CompactApproach.lean), [CompactJoining](Pythagorean/CompactJoining.lean), [RotationTest](Pythagorean/RotationTest.lean), [RotationFinite](Pythagorean/RotationFinite.lean) |
| Uniform overlap in compact images and integer coordinates | [Packing](Pythagorean/Packing.lean), [HomAtom](Pythagorean/HomAtom.lean), [Homogenize](Pythagorean/Homogenize.lean), [BoundedOnEvent](Pythagorean/BoundedOnEvent.lean) |

## Earlier conditional statements

The following reductions record intermediate stages of the proof. See [Current work](#current-work) for the remaining hypotheses in the strongest implication.

In [Inverse.lean](Pythagorean/Inverse.lean) the theorem `partitionRegular_of_squares` reduces the problem to finding one choice of weights and ultrafilter with the following properties.

* `RespectsTriangles` transfers vanishing nonnegative triangular averages to the chosen weights. A bound for each fixed grid suffices.
* `PairProperty` identifies the weighted two-coordinate limit with the second moment of a conditional expectation.
* `SquareFactorProperty` supplies a base whose first-coordinate events are independent of the opposite pair, together with an extension over that base. On this extension one needs ordinary relative mixing and cancellation in the middle slot for tests centred over a factor generated by the enlarged base and countably many finite phase lists.

The conditional theorem constructs the ordered reference copy, the joining and the approximations in `WeightedModelTheorem`. It does not establish the analytic inputs for the required weights. The formalization uses a countable product of order groups and a first-coordinate hypothesis on pullbacks to covering systems. It makes no ergodicity assumption on the resulting product with Haar probability.

The further implication `partitionRegular_of_representation` keeps the first two hypotheses above. It reduces the third to two inputs.

* [`RepresentationProblem`](Pythagorean/LabelExtension.lean) asks for a decomposition on the opposite pair and an ergodic extension with a countable collection of modes. Every surviving centred middle test has to be detected by one of those modes. The ordinary mixing and label collision estimates belong to this input.
* [`Labels.KernelProblem`](Pythagorean/KernelProblem.lean) asks for finite normalized orbits after a surviving arithmetic relation, subject to finite kernel orbits and escape at each of the three ratios. Lean separates this into `PrimeProblem` and `InfiniteProblem`. The former excludes nonzero relations killed by one prime. The latter concerns triples of elements of infinite order.

The representation uses the actual graphs at the ratios `legOne` and `legTwo`. These are respectively the even leg and the difference of squares divided by the hypotenuse. In this slot ordering the middle label belongs to the difference of squares.

The implication `partitionRegular_of_fields` reduces the kernel input further. It needs [an atom estimate](Pythagorean/Atoms.lean), [two projective corrections](Pythagorean/ProjectiveProblem.lean) and [two commuting field results](Pythagorean/FieldProblem.lean). The weights and representation hypotheses remain. From the Lean directory run `lake build Pythagorean.FieldCriterion` and `lake env lean CheckFields.lean` to inspect this statement.

The implication `partitionRegular_of_quotients` proves the two projective corrections using conditional uniformity on every finite group quotient and diffuseness at the three ratios in infinite bounded-exponent quotients. The proof works over both prime fields and the rationals. Run `lake build Pythagorean.QuotientCriterion` and `lake env lean CheckQuotients.lean` to inspect these hypotheses. The compact rotation test derives conditional uniformity from the representation input.

The implication [`partitionRegular_of_rigidity`](Pythagorean/RotationCriterion.lean) uses this rotation test and the countability condition [`RigidSecond`](Pythagorean/SecondQuotient.lean). For each prime, at most countably many homomorphisms to the cyclic group of that order may fail to be uniformly distributed at the second ratio. The proof uses [finite defect atoms](Pythagorean/DefectAtoms.lean), [the dual of an infinite group of bounded exponent](Pythagorean/PrimeDual.lean) and [a collision bound](Pythagorean/CollisionLimit.lean). Run `lake build Pythagorean.RotationCriterion` and `lake env lean CheckRotation.lean` to inspect the statement.

The implication [`partitionRegular_of_dichotomy`](Pythagorean/SpectralCriterion.lean) takes an additional step. It derives `PairProperty` and `RigidSecond` from one [pointwise condition](Pythagorean/Pointwise.lean) on characters of the positive rationals. This was [checked separately](https://github.com/jamesleng100/Pythagorean-Triples/actions/runs/52874401462). The condition is that the symbols for the second ratio converge to either zero or one. A finite-image character with limit one must be eventually periodic at primes. The reduction also needs ordinary triangle transfer, the two field inputs and the representation input.

| Spectral step | Source |
| --- | --- |
| Compact character group, finite kernels and probability measures | [Spectrum](Pythagorean/Spectrum.lean), [PositiveDefinite](Pythagorean/PositiveDefinite.lean), [KernelFourier](Pythagorean/KernelFourier.lean), [FourierMeasure](Pythagorean/FourierMeasure.lean) |
| Spectral integral for polynomial norms, convergence and idempotence | [VectorSpectrum](Pythagorean/VectorSpectrum.lean), [PairSymbol](Pythagorean/PairSymbol.lean), [StrongAverage](Pythagorean/StrongAverage.lean) |
| Fixed vectors, level sets and conditional expectation | [AverageEnergy](Pythagorean/AverageEnergy.lean), [PairFactor](Pythagorean/PairFactor.lean), [FixedProjection](Pythagorean/FixedProjection.lean), [PairProjection](Pythagorean/PairProjection.lean) |
| Finite Fourier test and countability of prime profiles | [FiniteUniform](Pythagorean/FiniteUniform.lean), [PrimeProfile](Pythagorean/PrimeProfile.lean), [TorsionSpectrum](Pythagorean/TorsionSpectrum.lean) |
| Interchanging limits and integrals before refining the filter | [Successive](Pythagorean/Successive.lean), [TailEnvelope](Pythagorean/TailEnvelope.lean), [ReverseFatou](Pythagorean/ReverseFatou.lean) |

Run `lake build Pythagorean.SpectralCriterion` and `lake env lean CheckSpectral.lean` for the statement and dependency report. The finite rectangles in [BoxWeights](Pythagorean/BoxWeights.lean) are an alternative to the logarithmically weighted sectors used in the draft. Estimates for the manuscript’s weights would require a transfer argument to apply directly to these rectangles.

The implication [`partitionRegular_of_grid_inputs`](Pythagorean/GridAperiodic.lean) uses the explicit weights above. It needs two arithmetic estimates for the second ratio, the two field inputs, and the representation. [Lean checked this implication and reported its dependencies](https://github.com/jamesleng100/Pythagorean-Triples/actions/runs/52878091948). Run `lake build Pythagorean.GridAperiodic` and `lake env lean CheckGrid.lean` to inspect them.

| Weights and character estimates | Source |
| --- | --- |
| Fixed grids, empirical measures and transfer | [Grid](Pythagorean/Grid.lean), [GridLaw](Pythagorean/GridLaw.lean), [BoxWeights](Pythagorean/BoxWeights.lean) |
| Local characters and geometric cancellation at a prime | [LocalLimit](Pythagorean/LocalLimit.lean), [BlockValues](Pythagorean/BlockValues.lean), [MiddleMean](Pythagorean/MiddleMean.lean), [Pretence](Pythagorean/Pretence.lean) |
| Residue distributions, prime squares and variance | [GridReduction](Pythagorean/GridReduction.lean), [RootCount](Pythagorean/RootCount.lean), [SmallPrime](Pythagorean/SmallPrime.lean) |
| Packing and mean square bound for large prime factors | [RootLines](Pythagorean/RootLines.lean), [LargePrime](Pythagorean/LargePrime.lean), [LargeFactors](Pythagorean/LargeFactors.lean), [LargeEnergy](Pythagorean/LargeEnergy.lean) |

[TailCriterion](Pythagorean/TailCriterion.lean) proves `Sieve.tail_estimate` and removes that hypothesis. For a character with square-summable discrepancy at primes, the ratio of its two stripped values concentrates at a unit complex number independent of the choice of rectangle. The centering uses the exact residue probabilities and the integer eighth root as the cutoff. See [the compiled module](https://github.com/jamesleng100/Pythagorean-Triples/actions/runs/52879009673), [the finite error bound](Pythagorean/EnergyTail.lean) and [the inner limit](Pythagorean/GridTail.lean). Run `lake build Pythagorean.TailCriterion` and `lake env lean CheckTail.lean`.

## Commuting operators and the arithmetic reduction

[CommutingCriterion](Pythagorean/CommutingCriterion.lean) derives the two field results from scalar classification, principal-unit estimates and additive rigidity. [OrdinaryCriterion](Pythagorean/OrdinaryCriterion.lean) reduces the weighted principal-unit estimates to statements on ordinary triangles. For the argument using minimal primes and two samples, see [the operator notes](operator-route.md).

| Step | Source |
| --- | --- |
| Uniform bound over finite sets of minimal primes | [ReturnWindow](Pythagorean/ReturnWindow.lean), [ProjectionBound](Pythagorean/ProjectionBound.lean), [JointImage](Pythagorean/JointImage.lean) |
| Elimination in each domain and separation of the two cases | [MinimalSupport](Pythagorean/MinimalSupport.lean), [TwoSamples](Pythagorean/TwoSamples.lean), [ResidueChoice](Pythagorean/ResidueChoice.lean), [ResidueCriterion](Pythagorean/ResidueCriterion.lean) |
| Additive tests and lifting to the original tuple | [LinearTest](Pythagorean/LinearTest.lean), [PerturbedTests](Pythagorean/PerturbedTests.lean), [AdditiveInput](Pythagorean/AdditiveInput.lean), [OrbitFromRow](Pythagorean/OrbitFromRow.lean) |
| Exchange of high-prime coordinates and bounds on moving atoms | [SparsePrimes](Pythagorean/SparsePrimes.lean), [MovingAtom](Pythagorean/MovingAtom.lean), [DrawExchange](Pythagorean/DrawExchange.lean), [PrimeEscape](Pythagorean/PrimeEscape.lean) |

At this stage one needs a refining ultrafilter, an ordinary sequence of weights and the following mathematical inputs.

- Fixed-grid cancellation for a non-pretentious character.
- Classification of scalar equations in prime and zero characteristic.
- The finite-value property for genuine principal units in each characteristic, from positive ordinary density of a module equation.
- A uniform additive perturbation estimate on ordinary triangles.
- The joining decomposition and label representation in `RepresentationProblem`.

The proof that a finite-value homomorphism of infinite image cannot satisfy a deterministic relation for the two ratios uses the first compact rotation test, a consequence of the representation input. The definition of the finite-value property permits exceptional primes with summable reciprocals.

## The reduction to linear forms

[LineCriterion](Pythagorean/LineCriterion.lean) replaces three of the above inputs by statements on linear forms. The two rotations have distinct prime norms. Their products by a common Gaussian integer allow the common norm to be cancelled. The rotated equations now involve four or eight pairwise nonproportional lines. A geometric restriction on the variables is still present. See [CheckLinear.lean](CheckLinear.lean) for the precise remaining statements.

| Step | Source |
| --- | --- |
| Divergence of the split-prime sum and the second-moment estimate | [SplitPrimes](Pythagorean/SplitPrimes.lean), [GaussianKatai](Pythagorean/GaussianKatai.lean), [RotationDensity](Pythagorean/RotationDensity.lean) |
| The linear forms and the three reductions | [LineSeparation](Pythagorean/LineSeparation.lean), [LinearCancellation](Pythagorean/LinearCancellation.lean), [PrincipalLines](Pythagorean/PrincipalLines.lean), [PairedError](Pythagorean/PairedError.lean) |
| Reduction to the complex numbers and the bounded-modulus case | [CountableData](Pythagorean/CountableData.lean), [BoundedScalar](Pythagorean/BoundedScalar.lean), [ScalarEscape](Pythagorean/ScalarEscape.lean) |
| Finite limits at the local identity | [TorusShift](Pythagorean/TorusShift.lean), [ClusterBound](Pythagorean/ClusterBound.lean), [BaireAngle](Pythagorean/BaireAngle.lean), [TargetLimits](Pythagorean/TargetLimits.lean) |
| Local power law and exceptional exponents | [ChooseBranch](Pythagorean/ChooseBranch.lean), [LocalWalk](Pythagorean/LocalWalk.lean), [LocalPower](Pythagorean/LocalPower.lean), [PowerZeros](Pythagorean/PowerZeros.lean) |
| Counting the exceptional slopes on the support | [SlopeCount](Pythagorean/SlopeCount.lean), [GridExceptions](Pythagorean/GridExceptions.lean), [PowerRigidity](Pythagorean/PowerRigidity.lean) |
| Classification in characteristic zero | [ClassifyComplex](Pythagorean/ClassifyComplex.lean), [RationalCriterion](Pythagorean/RationalCriterion.lean) |

[RationalCriterion](Pythagorean/RationalCriterion.lean) removes the characteristic-zero scalar hypothesis. It uses the rotation test from the representation hypothesis and the cancellation input for linear forms.

For the scalar problem the local argument uses the circle character dichotomy at the second ratio. Baire category detects an unbounded logarithm. Finite ambiguity in each circle projection then gives only finitely many limits. Dividing by a nearest multiplier makes the finite defect trivial in a neighbourhood of one. A bounded walk determines the local exponent. This is a variant of the argument in §12.

## From scalar equations to a question about coordinate faces

[FormsCriterion](Pythagorean/FormsCriterion.lean) reduces the prime-characteristic scalar problem to an equation involving four products of paired labels. [FacesCriterion](Pythagorean/FacesCriterion.lean) further reduces this to a statement in seven integer variables. At a generic sample, the value of a diffuse multiplicative function at the sum of the coordinates should lie outside the field generated by functions that each ignore one coordinate.

The remaining mathematical inputs to `partitionRegular_of_faces` are cancellation on four linear forms, the face assertion in every positive characteristic, the principal-unit assertion for diffuse labels over the prime fields and over the rationals, the additive estimate, and the representation of surviving tests on an extension. The theorem also takes the sequence of weights on ordinary triangles and the refining ultrafilter as parameters.

| Step | Source |
| --- | --- |
| Positive-characteristic scalar reduction | [FieldLines](Pythagorean/FieldLines.lean), [FormsCriterion](Pythagorean/FormsCriterion.lean) |
| Uniform control of atoms on ordinary intervals | [PrimeGap](Pythagorean/PrimeGap.lean), [ScaleBessel](Pythagorean/ScaleBessel.lean), [ConstantMass](Pythagorean/ConstantMass.lean), [OrdinaryAtom](Pythagorean/OrdinaryAtom.lean), [MovingSubgroups](Pythagorean/MovingSubgroups.lean) |
| Projection from seven integer variables and recovery of the sum | [FaceProjection](Pythagorean/FaceProjection.lean), [FaceCounting](Pythagorean/FaceCounting.lean), [FieldFaces](Pythagorean/FieldFaces.lean) |
| Generic samples, finite algebraic witnesses and the one-dimensional case | [FaceField](Pythagorean/FaceField.lean), [AlgebraicTransfer](Pythagorean/AlgebraicTransfer.lean), [SignedDiffuse](Pythagorean/SignedDiffuse.lean) |
| Minimal counterexamples, freezing coordinates, and positive list length | [LeastFace](Pythagorean/LeastFace.lean), [FreezeCube](Pythagorean/FreezeCube.lean), [PositiveWidth](Pythagorean/PositiveWidth.lean) |
| Rank reversal and conditional independence on a grid | [RankReversal](Pythagorean/RankReversal.lean), [FreeOutputs](Pythagorean/FreeOutputs.lean), [FreeGrid](Pythagorean/FreeGrid.lean) |
| Uniform degrees via a second ultrafilter | [StackedSamples](Pythagorean/StackedSamples.lean), [DegreeCompactness](Pythagorean/DegreeCompactness.lean) |
| Submodularity for signs and integer translation for two axes | [SignSpan](Pythagorean/SignSpan.lean), [FlagTranslation](Pythagorean/FlagTranslation.lean), [FlagSpan](Pythagorean/FlagSpan.lean) |
| Linear disjointness and descent of algebraic relations | [IndependentClosures](Pythagorean/IndependentClosures.lean), [FieldProjection](Pythagorean/FieldProjection.lean), [DegreeDescent](Pythagorean/DegreeDescent.lean) |
| Recovering coefficient fields and intersecting separable closures | [FractionRigidity](Pythagorean/FractionRigidity.lean), [FractionSupport](Pythagorean/FractionSupport.lean), [MixedFields](Pythagorean/MixedFields.lean) |
| Adjusting the fields attached to lattice directions | [LeastDirection](Pythagorean/LeastDirection.lean), [ChooseDirection](Pythagorean/ChooseDirection.lean), [AdditionDirection](Pythagorean/AdditionDirection.lean) |
| Derivations, strictness of powers, and the Frobenius obstruction | [MakeFrame](Pythagorean/MakeFrame.lean), [FieldSlopes](Pythagorean/FieldSlopes.lean), [StrictPowers](Pythagorean/StrictPowers.lean), [SlopeObstruction](Pythagorean/SlopeObstruction.lean) |
| Transfer on varying samples and two axes | [LayerTransfer](Pythagorean/LayerTransfer.lean), [UniformLayers](Pythagorean/UniformLayers.lean), [PlaneStack](Pythagorean/PlaneStack.lean) |
| Congruent dilations on a product of axes | [LayerObstruction](Pythagorean/LayerObstruction.lean), [GatherDilation](Pythagorean/GatherDilation.lean), [ArrayObstruction](Pythagorean/ArrayObstruction.lean) |
| Grid ranks and elimination using two shifted points | [GridArrangement](Pythagorean/GridArrangement.lean), [ProbeFamily](Pythagorean/ProbeFamily.lean), [CrossProbe](Pythagorean/CrossProbe.lean) |

The checked argument for §16 differs in a few details from the draft. It uses three derivations to prove a qualitative obstruction for powers of the characteristic. For moving indices, rank reversal takes place on the combined ultrafilter before a degree bound is extracted. Only the last axis has to be enlarged to include both signs. The [array obstruction](Pythagorean/ArrayObstruction.lean) starts with hypotheses on ranks, addition, and simultaneous dilation. The samples come from the simultaneous shift theorem. An axiom report for a conditional theorem gives no proof of its hypotheses.

## The face theorem and principal units

[PrincipalCriterion](Pythagorean/PrincipalCriterion.lean) contains the face theorem and the next combined criterion. The theorem `Faces.field_input` supplies the face estimate for every prime without extra assumptions. The infinitary removal argument and the passage from the balanced law to independent shifts are described in [the shift guide](shift-lemma.md).

The combined theorem `partitionRegular_of_principal` still needs cancellation on linear forms, the diffuse principal-unit estimate over both kinds of field, the additive estimate and a representation of the surviving correlations. The weights and refining ultrafilter are explicit parameters.

| Step | Source |
| --- | --- |
| Relative independence and removal for a downward-closed family | [RemovalInduction](Pythagorean/RemovalInduction.lean), [RemovalFreeze](Pythagorean/RemovalFreeze.lean), [RemovalTheorem](Pythagorean/RemovalTheorem.lean) |
| Comparing the two shift laws and proving simultaneous shifts | [ShiftMarginal](Pythagorean/ShiftMarginal.lean), [ShiftConfig](Pythagorean/ShiftConfig.lean), [ShiftTransfer](Pythagorean/ShiftTransfer.lean), [ShiftLemma](Pythagorean/ShiftLemma.lean) |
| From shifts to the full face theorem | [GridShiftCriterion](Pythagorean/GridShiftCriterion.lean), [PrincipalCriterion](Pythagorean/PrincipalCriterion.lean) |
| Finite nilpotent ideal and orbit labels | [PrincipalIdeal](Pythagorean/PrincipalIdeal.lean), [PrincipalRows](Pythagorean/PrincipalRows.lean), [PrincipalModels](Pythagorean/PrincipalModels.lean) |
| Induction on levels with a uniform threshold | [PrincipalIteration](Pythagorean/PrincipalIteration.lean), [PrincipalDiffuse](Pythagorean/PrincipalDiffuse.lean) |
| Haar inversion and the atom estimate for a single coset | [PrincipalDetection](Pythagorean/PrincipalDetection.lean), [PrincipalCosetAtoms](Pythagorean/PrincipalCosetAtoms.lean) |
| Uniform comparison of the two laws, independent of the height | [PrincipalCover](Pythagorean/PrincipalCover.lean), [PrincipalTolerance](Pythagorean/PrincipalTolerance.lean), [PrincipalComparison](Pythagorean/PrincipalComparison.lean) |
| Restoring the multiplier and fixing one tuple on the actual solutions | [PrincipalMultiplier](Pythagorean/PrincipalMultiplier.lean), [PrincipalSelection](Pythagorean/PrincipalSelection.lean), [PrincipalImprove](Pythagorean/PrincipalImprove.lean) |
| Separating one term of the local determinant | [PrincipalRemainder](Pythagorean/PrincipalRemainder.lean), [PrincipalAdjugate](Pythagorean/PrincipalAdjugate.lean), [PrincipalIsolate](Pythagorean/PrincipalIsolate.lean) |

[ProfileCriterion](Pythagorean/ProfileCriterion.lean) replaces both diffuse principal-unit assumptions with [one-dimensional detection](Pythagorean/PrincipalCuts.lean) and the existence of [local profiles](Pythagorean/PrincipalProfile.lean) in the two characteristics. It still assumes cancellation on linear forms, the additive estimate and the dynamical representation. See [the principal-unit guide](principal-route.md) for the two estimates used in §15 and the quantitative comparison of laws.

[FourierProfileCriterion](Pythagorean/FourierProfileCriterion.lean) reduces the local profiles to [scalar estimates](Pythagorean/PrincipalSignals.lean) for homomorphisms with fixed prime data modulo a sparse set. The argument includes the [torsion bound](Pythagorean/PrincipalLocalProfile.lean) for the finite group of local shifts. The subsequent [cyclic argument](cyclic-route.md) proves those scalar estimates from cyclic structure, including the local profiles in [characteristic zero](Pythagorean/LocalRational.lean) and [every positive characteristic](Pythagorean/ProfilePrime.lean).

## The additive estimate

The [additive argument](additive-route.md) tracks §13. The [single-scale problem](Pythagorean/BandNormalize.lean) asks for a uniform bound when the size of the three row differences lies between one and a fixed constant.

| Step | Source |
| --- | --- |
| Splitting maps with finite defect | [DefectPattern](Pythagorean/DefectPattern.lean), [DefectSplit](Pythagorean/DefectSplit.lean) |
| Overlap majorant and character average | [BandMajorant](Pythagorean/BandMajorant.lean), [BandSpectrum](Pythagorean/BandSpectrum.lean) |
| Leaving one arbitrary bounded input | [CubePeel](Pythagorean/CubePeel.lean), [CubeRemain](Pythagorean/CubeRemain.lean) |
| Excluding light values on a narrow band | [BandFibres](Pythagorean/BandFibres.lean), [BandRare](Pythagorean/BandRare.lean) |
| Selecting two radii and seven old heavy inputs | [BandScales](Pythagorean/BandScales.lean), [BandSelect](Pythagorean/BandSelect.lean), [BandPin](Pythagorean/BandPin.lean) |
| Comparison and extraction of a single annulus | [BandContrast](Pythagorean/BandContrast.lean), [BandAnnulus](Pythagorean/BandAnnulus.lean) |
| Normalized additive input and combined implication | [BandNormalize](Pythagorean/BandNormalize.lean), [AnnulusCriterion](Pythagorean/AnnulusCriterion.lean) |
| Removing powers and testing the remaining phases | [DriftProjection](Pythagorean/DriftProjection.lean), [DriftRegular](Pythagorean/DriftRegular.lean), [DriftFactor](Pythagorean/DriftFactor.lean), [DriftApprox](Pythagorean/DriftApprox.lean) |
| Logarithmic correction and exceptional rays | [DriftTable](Pythagorean/DriftTable.lean), [DriftZeros](Pythagorean/DriftZeros.lean) |
| Compact lifts, rectangles and weighted small sets | [DriftHull](Pythagorean/DriftHull.lean), [DriftPanels](Pythagorean/DriftPanels.lean), [DriftCombine](Pythagorean/DriftCombine.lean) |
| Recovery of the original error and the conclusion of §13 | [DriftRecover](Pythagorean/DriftRecover.lean), [DriftUniform](Pythagorean/DriftUniform.lean), [DriftCriterion](Pythagorean/DriftCriterion.lean) |

## Checking the source

The project uses Lean and Mathlib v4.33.0. With Elan installed, start in the repository root. For the Frantzikinakis–Host statements alone, the following commands use [CheckFH.lean](CheckFH.lean) and 116 project modules.

```sh
cd lean
lake exe cache get
lake build Pythagorean.FrantzikinakisHost
lake env lean CheckFH.lean
```

To include the Pythagorean result and audit the whole project, continue in the Lean directory.

```sh
lake build
lake env lean Check.lean
```

To check the square-factor reduction alone, run `lake build Pythagorean.Inverse` followed by `lake env lean CheckSquare.lean` from the Lean directory. To see the representation inputs and their dependency checks, run `lake build Pythagorean.LabelExtension Pythagorean.Stabilizer` and `lake env lean CheckModes.lean`.

[Check.lean](Check.lean) checks the dependencies of the project theorems and prints selected axiom lists. The permitted foundations are `propext`, `Classical.choice` and `Quot.sound`. GitHub runs the checks on the [formalization branch](https://github.com/jamesleng100/Pythagorean-Triples/actions/workflows/lean.yml?query=branch%3Alean-formalization). See the [work log](work-log.md) for checked milestones.
