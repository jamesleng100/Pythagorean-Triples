# Resuming the Lean formalization

The target is [Partition regularity of Pythagorean triples via a weighted inverse theorem](../partition-simple.tex). The conclusion for arbitrary finite colourings is [PartitionRegular](Pythagorean/Basic.lean). **Its unconditional proof remains open in Lean.**

## Last complete checkpoint

[744dd890](https://github.com/jamesleng100/Pythagorean-Triples/actions/runs/53092912122) compiled and passed the dependency audit on 1 January 2027. The audit covered 6,520 imported theorem declarations, including generated lemmas. The checked combined implication is [Joint.partitionRegular_of_extension](Pythagorean/JointCriterion.lean).

The proof of both linear estimates uses [Cube.Structure](Pythagorean/CubeStructure.lean), motivated by [Frantzikinakis and Host, Theorem 8.1](https://arxiv.org/pdf/1403.0945). The same hypothesis implies the full [additive estimate](Pythagorean/DriftCriterion.lean). The dynamical hypothesis is the [extension problem](Pythagorean/JointCriterion.lean), which uses the least relatively closed factor for the second-leg ratio. The filter in this implication is an ultrafilter refining the five successive limits. The theorem `Joint.partitionRegular_of_all_extensions` chooses the refinement.

## What to run

Check [the latest workflow](https://github.com/jamesleng100/Pythagorean-Triples/actions/workflows/lean.yml?query=branch%3Alean-formalization) for changes since the checkpoint. Use the pinned Lean and Mathlib v4.33.0, working from this directory.

```sh
lake exe cache get
lake build Pythagorean.JointCriterion
lake build
lake env lean Check.lean
lake env lean CheckFaces.lean
```

The [workflow](../.github/workflows/lean.yml) runs all the specialized checks as well. After a failed build, `lake env python3 diagnose.py` collects secondary diagnostics from the unfinished files. Always verify corrections with a full build and dependency audit.

## Next argument

[LawJoining](Pythagorean/LawJoining.lean) gives conditional pair independence after taking the least relatively closed enlargement. [SatingTower](Pythagorean/SatingTower.lean) verifies the abstract scheduling argument. Connect it to the [weighted systems](Pythagorean/SatingObject.lean) by constructing an inverse limit, projecting to each level and verifying density of the old tests. The crossing, line representation and transport arguments remain to be proved. See [work-log.md](work-log.md) to distinguish individual modules checked in a partial run from complete audits.

