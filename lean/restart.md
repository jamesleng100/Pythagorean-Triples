# Resuming the Lean formalization

The target is [Partition regularity of Pythagorean triples via a weighted inverse theorem](../partition-simple.tex). The conclusion for arbitrary finite colourings is [PartitionRegular](Pythagorean/Basic.lean). **Its unconditional proof remains open in Lean.**

## Last complete checkpoint

[2894eb7c](https://github.com/jamesleng100/Pythagorean-Triples/actions/runs/53070967047) compiled and passed the dependency audit on 1 January 2027. The audit covered 5,091 imported theorem declarations, including generated lemmas. The checked combined implication is [partitionRegular_of_prime_profiles](Pythagorean/CyclicPrimeCriterion.lean).

The proof of both linear estimates uses [Cube.Structure](Pythagorean/CubeStructure.lean), motivated by [Frantzikinakis and Host, Theorem 8.1](https://arxiv.org/pdf/1403.0945). The other mathematical hypotheses include the scalar profiles in positive characteristic, the additive estimate and the dynamical representation. The ordinary weights and a refining ultrafilter are parameters of the implication.

## What to run

Check [the latest workflow](https://github.com/jamesleng100/Pythagorean-Triples/actions/workflows/lean.yml?query=branch%3Alean-formalization) for changes since the checkpoint. Use the pinned Lean and Mathlib v4.33.0, working from this directory.

```sh
lake exe cache get
lake build Pythagorean.CyclicPrimeCriterion
lake build
lake env lean Check.lean
lake env lean CheckFaces.lean
```

The [workflow](../.github/workflows/lean.yml) runs all the specialized checks as well. After a failed build, `lake env python3 diagnose.py` collects secondary diagnostics from the unfinished files. Always verify corrections with a full build and dependency audit.

## Next argument

[LocalRational](Pythagorean/LocalRational.lean) proves `Cube.Structure.rational_profile`. [CyclicPrimeCriterion](Pythagorean/CyclicPrimeCriterion.lean) removes the characteristic-zero Fourier profile from the remaining hypotheses. The next target is the [positive-characteristic profile](prime-route.md). The [cyclic estimates](cyclic-route.md) and [principal-unit argument](principal-route.md) give the earlier steps. See [work-log.md](work-log.md) to distinguish individual modules checked in a partial run from complete audits.

