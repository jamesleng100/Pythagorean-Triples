# Resuming the Lean formalization

The target is [Partition regularity of Pythagorean triples via a weighted inverse theorem](../partition-simple.tex). The conclusion for arbitrary finite colourings is [PartitionRegular](Pythagorean/Basic.lean). **Its unconditional proof remains open in Lean.**

## Last complete checkpoint

[b6150d77](https://github.com/jamesleng100/Pythagorean-Triples/actions/runs/53137052029) compiled and passed the dependency audit on 1 January 2027. The audit covered 9,180 imported theorem declarations, including generated lemmas. The checked combined implication is [partitionRegular_of_inverse](Pythagorean/FHConclusion.lean).

[The structure theorems](Pythagorean/FrantzikinakisHost.lean) now require only the additive inverse hypothesis. The U² cases do not require that hypothesis. [FHConclusion](Pythagorean/FHConclusion.lean) derives both the Fejér estimate and Cube.Structure. The existing transport, projection and sating arguments then give the partition-regularity implication.

## What to run

Check [the latest workflow](https://github.com/jamesleng100/Pythagorean-Triples/actions/workflows/lean.yml?query=branch%3Alean-formalization) for changes since the checkpoint. Use the pinned Lean and Mathlib v4.33.0, working from this directory.

```sh
lake exe cache get
lake build Pythagorean.FrantzikinakisHost
lake env lean CheckFH.lean
lake build Pythagorean.HKFiniteIff Pythagorean.FHUniformity
lake build Pythagorean.FHConclusion
lake build
lake env lean Check.lean
lake env lean CheckFaces.lean
```

The first three commands suffice for the standalone Frantzikinakis–Host statements. The [workflow](../.github/workflows/lean.yml) runs all the specialized checks as well. After a failed build, `lake env python3 diagnose.py` collects secondary diagnostics from the unfinished files. Always verify corrections with a full build and dependency audit.

## Paused work

The [drafts](drafts/) have been removed from the library imports. The AffineElliott sources were inventoried without starting the external build. No toolchain migration has been made.

## Next argument

The next unproved mathematical input is [Scale.Inverse](Pythagorean/HKInverse.lean). The [module form](Pythagorean/HKModule.lean) isolates the piece of Szegedy’s higher-order Fourier decomposition which would suffice. The [finite criterion](Pythagorean/HKFinite.lean) is an alternative formulation. See [the proof guide](host-kra-route.md) for the mathematical comparison with the literature. The conditional structure theorem and its Pythagorean application are complete at this checkpoint. See [work-log.md](work-log.md) to distinguish individual modules checked in a partial run from complete audits.

