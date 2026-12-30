# Lean formalization of partition regularity

**In progress.** The goal is [`Pythagorean.PartitionRegular`](Pythagorean/Basic.lean). The arbitrary-colour theorem has no unconditional proof in this directory yet. The associated manuscript is the [simplified finite-colour draft](../partition-simple.tex).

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
| The conditional implication to partition regularity | [Models](Pythagorean/Models.lean) |

The hypothesis `WeightedModelTheorem` is an explicit proposition. It includes the existence of a suitable extension, a joining with specified marginal and independence properties, and an approximation of the conditional colour tests by compact phases. Proving it for every compact metrizable ergodic multiplicative action would close this route. An axiom report for a conditional theorem does not prove its hypotheses.

## Checking the source

The project uses Lean and Mathlib v4.33.0. With Elan installed, run these commands from the repository root.

```sh
cd lean
lake exe cache get
lake build
lake env lean Check.lean
```

[Check.lean](Check.lean) checks the dependencies of the project theorems and prints selected axiom lists. The permitted foundations are `propext`, `Classical.choice` and `Quot.sound`. GitHub runs the checks on the [formalization branch](https://github.com/jamesleng100/Pythagorean-Triples/actions/workflows/lean.yml?query=branch%3Alean-formalization). See the [work log](work-log.md) for checked milestones.
