# Resuming the Lean formalization

The target is [Partition regularity of Pythagorean triples via a weighted inverse theorem](../partition-simple.tex). The conclusion for arbitrary finite colourings is [PartitionRegular](Pythagorean/Basic.lean). **Its unconditional proof remains open in Lean.**

## Last complete checkpoint

[a8e067bf](https://github.com/jamesleng100/Pythagorean-Triples/actions/runs/53105098689) compiled and passed the dependency audit on 1 January 2027. The audit covered 7,272 imported theorem declarations, including generated lemmas. The checked combined implication is [Lines.partitionRegular_of_projections](Pythagorean/LineProjectionCriterion.lean).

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

[CrossFinish](Pythagorean/CrossFinish.lean) proves the two key conclusions of the operator square from the actual conditional laws. [CrossAlternative](Pythagorean/CrossAlternative.lean) proves the dichotomy for a line of the row and the active space of the column. [CrossEliminate](Pythagorean/CrossEliminate.lean) reduces single-law spanning to a statement about two independent samples. Next construct measurable lists for these laws, pass from single crossings to conditional samples at one state, and establish component membership and transport. The [crossing notes](crossing-route.md) describe the operator proof. See [work-log.md](work-log.md) to distinguish individual modules checked in a partial run from complete audits.

