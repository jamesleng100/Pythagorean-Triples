# Resuming the Lean formalization

The target is [Partition regularity of Pythagorean triples via a weighted inverse theorem](../partition-simple.tex). The conclusion for arbitrary finite colourings is [PartitionRegular](Pythagorean/Basic.lean). **Its unconditional proof remains open in Lean.**

## Last complete checkpoint

[70c1fad4](https://github.com/jamesleng100/Pythagorean-Triples/actions/runs/53121675663) compiled and passed the dependency audit on 1 January 2027. The audit covered 8,357 imported theorem declarations, including generated lemmas. The checked combined implication is [partitionRegular_of_structure](Pythagorean/CyclicOnly.lean).

The sole remaining hypothesis [Cube.Structure](Pythagorean/CubeStructure.lean) is a cyclic structure estimate for multiplicative phases. The implication from the [specific Fejér remainder estimate](Pythagorean/FejerInput.lean) in [Frantzikinakis and Host, Theorem 8.1](https://arxiv.org/pdf/1403.0945#page=47) also passed the audit. All transport, projection and sating arguments are included in the checked reduction.

## What to run

Check [the latest workflow](https://github.com/jamesleng100/Pythagorean-Triples/actions/workflows/lean.yml?query=branch%3Alean-formalization) for changes since the checkpoint. Use the pinned Lean and Mathlib v4.33.0, working from this directory.

```sh
lake exe cache get
lake build Pythagorean.FejerInput
lake build
lake env lean Check.lean
lake env lean CheckFaces.lean
```

The [workflow](../.github/workflows/lean.yml) runs all the specialized checks as well. After a failed build, `lake env python3 diagnose.py` collects secondary diagnostics from the unfinished files. Always verify corrections with a full build and dependency audit.

## Paused work

The [drafts](drafts/) have been removed from the library imports. The AffineElliott sources were inventoried without starting the external build. No toolchain migration has been made.

## Next argument

Use [the shift argument](shift-route.md) to derive `Cube.Structure` from the interval detection result in `AffineElliott.FixedPrimeInverse`. This requires a bridge for cyclic norms and a verified common toolchain. Keep [the higher-order Fourier outline](fejer-route.md) as a separate possible approach. See [work-log.md](work-log.md) to distinguish individual modules checked in a partial run from complete audits.

