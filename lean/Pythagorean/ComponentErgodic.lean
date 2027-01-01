import Pythagorean.ComponentMean
import Pythagorean.ComponentClosed

/-!
# Ergodicity of almost every component and its ergodic marginals
-/

noncomputable section

namespace Pythagorean.Components

open MeasureTheory ProbabilityTheory Filter Set Joint Spectrum Sieve Successive
open scoped ProbabilityTheory Topology

variable {X Y : Type} [m : MeasurableSpace X] [StandardBorelSpace X]
  {μ : Measure X} [IsProbabilityMeasure μ] {T : Action μ}

theorem trivial_of_same {K : Kernel X X} (h : ∀ᵐ y ∂μ, K y = μ) {A : Set X}
    (ha : MeasurableSet[fixed μ K] A) : μ A = 0 ∨ μ Aᶜ = 0 := by
  by_cases hc : μ Aᶜ = 0
  · exact Or.inr hc
  left
  apply measure_eq_zero_iff_ae_notMem.mpr
  filter_upwards [h,ha.2] with y hy hA hyA
  rw [hy] at hA
  exact hc (ae_iff.mp (hA.mono fun _ he => he.mpr hyA))

theorem ergodic (hs : Cube.Structure) (T : Action μ) :
    ∀ᵐ x ∂μ, Invariant.JointlyErgodic T.T (component T x) := by
  letI : Countable (samples X) := (samples_countable X).to_subtype
  let K := component T
  have hd (B : samples X) := component_vanishes hs (difference_meas K (sample_meas B.2))
    (difference_bound K B.1) (difference_centered (invariants_le T) (sample_meas B.2))
  filter_upwards [preserving hs T,same_kernel (μ := μ) (invariants_le T),
    tower (μ := μ) (invariants_le T) (invariants_le T) le_rfl,ae_all_iff.mpr hd]
    with x hx he ht hd' A ha hi
  apply trivial_of_same he
  exact fixed_of_tests ht ha fun B hb => hd' ⟨B,hb⟩ (onComponent T x hx) rfl A hi

variable [n : MeasurableSpace Y] [MeasurableSpace.CountablyGenerated Y]
  {ν : Measure Y} [IsProbabilityMeasure ν] {S : Action ν} {π : X → Y}

theorem project_to_ergodic (hs : Cube.Structure) (he : Invariant.JointlyErgodic S.T ν)
    (hp : MeasurePreserving π μ ν) (hq : ∀ q x, π (T.T q x) = S.T q (π x)) :
    ∀ᵐ x ∂μ, MeasurePreserving π (component T x) ν := by
  have hm := hp.measurable
  have h : ∀ᵐ x ∂μ, (component T x).map π = ν := by
    apply ae_ext
    intro A ha
    have hA := sample_meas ha
    have hB := hm hA
    have hz := pull_mean (T := T) hp (fun q => Eventually.of_forall (hq q))
      (ergodic_mean (first_haar hs) he hA)
    rw [pull_centre hp hA] at hz
    let f (x : X) := ind (π ⁻¹' A) x - μ.real (π ⁻¹' A)
    have hi : Integrable f μ := (ind_integrable hB).sub (integrable_const _)
    have h₀ := T.koopman.fixed_limit (haar_scalar (first_haar hs)) hz
    have hc := (conditional_expectation h₀ hz hi (centre_apply hB)).symm.trans
      (Lp.coeFn_zero ℝ 2 μ)
    filter_upwards [(local_mean (invariants_le T) hi).trans hc] with x hx
    change (∫ y, ind (π ⁻¹' A) y - μ.real (π ⁻¹' A) ∂component T x) = 0 at hx
    rw [integral_sub (ind_integrable hB) (integrable_const _),ind_integral hB,
      integral_const,probReal_univ,one_smul] at hx
    have hh := sub_eq_zero.mp hx
    rw [Measure.real,Measure.map_apply hm hA]
    exact hh.trans (congrArg ENNReal.toReal (hp.measure_preimage hA.nullMeasurableSet))
  exact h.mono fun _ hx => ⟨hm,hx⟩

end Pythagorean.Components

