# Resuming the Lean formalization

Paused on 31 December 2026 at the author's request. The target manuscript is [Partition regularity of Pythagorean triples via a weighted inverse theorem](../partition-simple.tex). The goal is the theorem for arbitrary finite colourings in [Basic.lean](Pythagorean/Basic.lean). **The unconditional theorem remains open in Lean.**

## Reproducible checkpoints

- The last complete build and dependency audit confirmed before pausing was [f02e72b2](https://github.com/jamesleng100/Pythagorean-Triples/actions/runs/52924095931). It checked 4,536 declarations including generated lemmas. [FourierProfileCriterion](Pythagorean/FourierProfileCriterion.lean) gives the combined conditional implication at that point.
- [Run 52927902367](https://github.com/jamesleng100/Pythagorean-Triples/actions/runs/52927902367) compiled the scalar twist implication in [SignalTwist](Pythagorean/SignalTwist.lean), the common eight-slot detection theorem in [CubeLines](Pythagorean/CubeLines.lean), and the conditional linear cancellation in [CubeCancellation](Pythagorean/CubeCancellation.lean). That build failed elsewhere. The next commit addressed errors in SignalPowers and SignalMoving.
- The newer files, including [CubeCriterion](Pythagorean/CubeCriterion.lean) and [CubeMoving](Pythagorean/CubeMoving.lean), were awaiting validation when work stopped. See the [latest branch run](https://github.com/jamesleng100/Pythagorean-Triples/actions/workflows/lean.yml?query=branch%3Alean-formalization) for its result.

## Where to restart

1. Check the latest workflow log for the first failing module. With Lean and Mathlib v4.33.0, run the following from this directory.

```sh
lake exe cache get
lake build Pythagorean.CubeCriterion Pythagorean.CubeMoving
lake build
lake env lean Check.lean
lake env lean CheckFaces.lean
```

2. The main new implication is `partitionRegular_of_cyclic_structure`. The two linear estimates use the same hypothesis [Cube.Structure](Pythagorean/CubeStructure.lean) motivated by [Frantzikinakis and Host, Theorem 8.1](https://arxiv.org/pdf/1403.0945). This analytic input has no Lean proof here. The other inputs still include the scalar Fourier profiles in characteristic zero and positive characteristic, the additive estimate, and the dynamical representation. The ordinary weights and refining ultrafilter are explicit parameters. The [work log](work-log.md) distinguishes partial builds from complete audits.
3. The moving-phase work goes from [SignalGram](Pythagorean/SignalGram.lean) and [SignalTwist](Pythagorean/SignalTwist.lean) through [SignalUniform](Pythagorean/SignalUniform.lean) to the replacement of one slot in [CubeReplace](Pythagorean/CubeReplace.lean). [CubePivot](Pythagorean/CubePivot.lean), [CubeTelescope](Pythagorean/CubeTelescope.lean) and [CubeMoving](Pythagorean/CubeMoving.lean) are the last new drafts. They target the comparison on each fixed plane residue class, weighted by its empirical mass. The statement permits empty classes.
4. After validating that comparison, the next step in §15 is uniformity over varying character tests and the comparison of fixed local factors in [PrincipalSignals](Pythagorean/PrincipalSignals.lean). See [principal-route.md](principal-route.md) and [shift-lemma.md](shift-lemma.md) for earlier milestones.

Do not infer a proof of a hypothesis from a passing dependency audit of an implication.

