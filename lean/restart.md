# Resuming the Lean formalization

The target is [Partition regularity of Pythagorean triples via a weighted inverse theorem](../partition-simple.tex). The conclusion for arbitrary finite colourings is [PartitionRegular](Pythagorean/Basic.lean). **Its unconditional proof remains open in Lean.**

## Last complete checkpoint

[9e48ec4f](https://github.com/jamesleng100/Pythagorean-Triples/actions/runs/53069530866) compiled and passed the dependency audit on 1 January 2027. The audit covered 4,939 imported theorem declarations, including generated lemmas. The checked combined implication is [partitionRegular_of_cyclic_structure](Pythagorean/CubeCriterion.lean).

The proof of both linear estimates uses [Cube.Structure](Pythagorean/CubeStructure.lean), motivated by [Frantzikinakis and Host, Theorem 8.1](https://arxiv.org/pdf/1403.0945). The other mathematical hypotheses include the scalar profiles in characteristic zero and in positive characteristic, the additive estimate and the dynamical representation. The ordinary weights and a refining ultrafilter are parameters of the implication.

## What to run

Check [the latest workflow](https://github.com/jamesleng100/Pythagorean-Triples/actions/workflows/lean.yml?query=branch%3Alean-formalization) for changes since the checkpoint. Use the pinned Lean and Mathlib v4.33.0, working from this directory.

```sh
lake exe cache get
lake build Pythagorean.CubeCriterion Pythagorean.CubeUniform Pythagorean.LocalMass
lake build
lake env lean Check.lean
lake env lean CheckFaces.lean
```

The [workflow](../.github/workflows/lean.yml) runs all the specialized checks as well. After a failed build, `lake env python3 diagnose.py` collects secondary diagnostics from the unfinished files. Always verify corrections with a full build and dependency audit.

## Next argument

[CubeUniform](Pythagorean/CubeUniform.lean) gives the moving comparison uniformly over varying character tests. [LocalMass](Pythagorean/LocalMass.lean) compares the sizes of the lattice residue classes. The next target is `Principal.FourierProfile 1` under cyclic structure. The general plan is in [cyclic-route.md](cyclic-route.md), with the earlier principal-unit argument in [principal-route.md](principal-route.md). See [work-log.md](work-log.md) to distinguish individual modules checked in a partial run from complete audits.

