# Resuming the Lean formalization

The target is [Partition regularity of Pythagorean triples via a weighted inverse theorem](../partition-simple.tex). The conclusion for arbitrary finite colourings is [PartitionRegular](Pythagorean/Basic.lean). **Its unconditional proof remains open in Lean.**

## Last complete checkpoint

[a526051c](https://github.com/jamesleng100/Pythagorean-Triples/actions/runs/53083716701) compiled and passed the dependency audit on 1 January 2027. The audit covered 5,915 imported theorem declarations, including generated lemmas. The checked combined implication is [partitionRegular_of_structure_representation](Pythagorean/DriftCriterion.lean).

The proof of both linear estimates uses [Cube.Structure](Pythagorean/CubeStructure.lean), motivated by [Frantzikinakis and Host, Theorem 8.1](https://arxiv.org/pdf/1403.0945). The same hypothesis implies the full [additive estimate](Pythagorean/DriftCriterion.lean). The remaining dynamical hypothesis is [the representation problem](Pythagorean/LabelExtension.lean). The ordinary weights and a refining ultrafilter are parameters of the implication.

## What to run

Check [the latest workflow](https://github.com/jamesleng100/Pythagorean-Triples/actions/workflows/lean.yml?query=branch%3Alean-formalization) for changes since the checkpoint. Use the pinned Lean and Mathlib v4.33.0, working from this directory.

```sh
lake exe cache get
lake build Pythagorean.DriftCriterion
lake build
lake env lean Check.lean
lake env lean CheckFaces.lean
```

The [workflow](../.github/workflows/lean.yml) runs all the specialized checks as well. After a failed build, `lake env python3 diagnose.py` collects secondary diagnostics from the unfinished files. Always verify corrections with a full build and dependency audit.

## Next argument

Establish the joint character tests on the ratios 2mn/(m²+n²) and (m²−n²)/(m²+n²). First treat the case of an aperiodic character on a fixed grid. For the remaining characters, the concentration estimate has to cover both linear coordinates as well as the two quadratic forms. See [work-log.md](work-log.md) to distinguish individual modules checked in a partial run from complete audits.

