# Resuming the Lean formalization

The target is [Partition regularity of Pythagorean triples via a weighted inverse theorem](../partition-simple.tex). The conclusion for arbitrary finite colourings is [PartitionRegular](Pythagorean/Basic.lean). **Its unconditional proof remains open in Lean.**

## Last complete checkpoint

[cfcbcc2a](https://github.com/jamesleng100/Pythagorean-Triples/actions/runs/53109347927) compiled and passed the dependency audit on 1 January 2027. The audit covered 7,545 imported theorem declarations, including generated lemmas. The checked combined implication is [Lines.partitionRegular_of_projections](Pythagorean/LineProjectionCriterion.lean).

The arithmetic input is [Cube.Structure](Pythagorean/CubeStructure.lean), motivated by [Frantzikinakis and Host, Theorem 8.1](https://arxiv.org/pdf/1403.0945). Lean derives the two linear estimates and the full [additive estimate](Pythagorean/DriftCriterion.lean) from it. The outstanding dynamical hypothesis is [Lines.ProjectionProblem](Pythagorean/LineProjectionCriterion.lean) at an ultrafilter refining the five successive limits. The theorem `Lines.partitionRegular_of_all_projections` chooses the refinement when the projection result is available for all of them.

## What to run

Check [the latest workflow](https://github.com/jamesleng100/Pythagorean-Triples/actions/workflows/lean.yml?query=branch%3Alean-formalization) for changes since the checkpoint. Use the pinned Lean and Mathlib v4.33.0, working from this directory.

```sh
lake exe cache get
lake build Pythagorean.LineProjectionCriterion
lake build
lake env lean Check.lean
lake env lean CheckFaces.lean
```

The [workflow](../.github/workflows/lean.yml) runs all the specialized checks as well. After a failed build, `lake env python3 diagnose.py` collects secondary diagnostics from the unfinished files. Always verify corrections with a full build and dependency audit.

## Next argument

The proof through §8 is described in [line-lists.md](line-lists.md). In §9 [CodeVary](Pythagorean/CodeVary.lean) establishes the component decisions and [CodeTag](Pythagorean/CodeTag.lean) provides a measurable comparison of the resulting types. Next show countability of realized types, agreement across positions, and transport invariance. Then prove the transition identities for matches of a fixed type. [The transport plan](transport-route.md) describes an approach to §11 using a reference fibre and stabilizers. See [work-log.md](work-log.md) to distinguish individual modules checked in a partial run from complete audits.

