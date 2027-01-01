import Pythagorean.JointRotationTest
import Pythagorean.DriftCriterion

/-!
# Arithmetic inputs independent of any representation theorem

The character argument supplies compact rotations. The finite-orbit
kernel and the opposite-pair marginal follow for the same weights.
-/

noncomputable section

namespace Pythagorean

open Sieve Labels Recovery Commuting Gaussian PrimeScale Principal
open Spectrum Filter Successive

variable {P : Ultrafilter Five}

namespace Cube.Structure

variable (hs : Cube.Structure)

include hs

theorem scalar_cancellation : Cancellation :=
  cancellation_of_inputs tail_estimate (fixed_of_linear (hs.linear Signal.residue_means)).estimate

theorem pair_property (hp : (P : Filter Five) ≤ five) : PairProperty weights P :=
  ((dichotomy_of_cancellation hs.scalar_cancellation).lift fatou_five hp).pairs

theorem principal_problem (hp : (P : Filter Five) ≤ five) {K : Type} [Field K]
    (hf : Profiles (Principal.models K)) : PrincipalProblem K weights P :=
  principal_of_ordinary (K := K) hp (hs.rotation hp) (ordinary_of_lines (K := K)
    (principal_of_diffuse (K := K) (diffuse_principal (coset_atoms hs.line_detection)
      (improvement hf))))

theorem prime_field (hp : (P : Filter Five) ≤ five) : PrimeFieldProblem weights P :=
  Commuting.prime_field (hs.rotation hp)
    (fun p _ => Local.prime_scalar hp hs.scalar_cancellation (hs.rotation hp)
      (Faces.field_lines (Faces.field_of_grid_shifts Faces.grid_shifts p)))
    (fun p _ => hs.principal_problem (K := ZMod p) hp
      (prime_profiles (hs.prime_profile Fact.out)))

theorem rational_field (hp : (P : Filter Five) ≤ five) : RationalFieldProblem weights P :=
  Commuting.rational_field (hs.rotation hp)
    (Local.rational_scalar hp hs.scalar_cancellation (hs.rotation hp))
    (hs.principal_problem (K := ℚ) hp (rational_profiles hs.rational_profile))
    (transfer.mono hp) (additive_of_lines hs.additive_lines)

theorem kernel (hp : (P : Filter Five) ≤ five) : KernelProblem weights P := by
  have h : RotationTest weights P := hs.rotation hp
  have hd : SecondDiffuse weights P := ((dichotomy_of_cancellation hs.scalar_cancellation).torsion hp).rigid.diffuse
  have hv : DiffuseQuotients weights P := hd.quotients h CompactTest.infinite_quotient
  have ho : OperatorPrime weights P := OperatorPrime.of_field (hs.prime_field hp)
  intro A H Λ _ _ _ _ _ σ γ R hk he
  exact KernelProblem.of_projective h.atoms (ProjectivePrime.of_quotients hv h.finite)
    (ProjectiveRational.of_quotients hv h.finite) ho
    (OperatorRational.of_field ho (hs.rational_field hp)) σ γ R hk he

end Cube.Structure

theorem partitionRegular_of_structure_squares (hp : (P : Filter Five) ≤ five)
    (hs : Cube.Structure) (h : SquareFactorProperty weights P) : PartitionRegular :=
  partitionRegular_of_squares (transfer.mono hp) (hs.pair_property hp) h

end Pythagorean

