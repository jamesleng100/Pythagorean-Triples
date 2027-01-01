import Pythagorean.ComponentLaw
import Pythagorean.ComponentInvariant
import Pythagorean.LawStability

/-!
# Revealing a second coordinate on a component

Disintegrate first over the base and then over the base with a
coordinate adjoined. Stationarity under the finer kernel transfers
to every stationary restriction for the coarser one.
-/

noncomputable section

namespace Pythagorean.Components

open MeasureTheory ProbabilityTheory Filter Set Relative
open scoped ProbabilityTheory

variable {X Y : Type} {V : MeasurableSpace X} {U : MeasurableSpace Y} [m : MeasurableSpace X] [StandardBorelSpace X]
  {μ : Measure X} [IsProbabilityMeasure μ] {K L : Kernel X X}
  [IsMarkovKernel K] [IsMarkovKernel L]

theorem fixed_mono (hk : K ∘ₘ μ = μ) (hl : L ∘ₘ μ = μ)
    (he : ∀ᵐ x ∂μ, L ∘ₘ K x = K x) :
    fixed μ K ≤ fixed μ L := by
  intro A ha
  apply fixed_of_tests hl (fixed_le _ ha)
  intro B hb
  have hm := sample_meas hb
  rw [integral_fixed hk ha (difference_integrable L hm)]
  apply integral_eq_zero_of_ae
  filter_upwards [ae_restrict_of_ae he] with x hx
  rw [← setIntegral_univ,test_formula L hm,Measure.restrict_univ,hx,sub_self]
  rfl

variable [n : MeasurableSpace Y] [StandardBorelSpace Y] {σ : X → Y}

theorem adjoin_coordinate (hv : V ≤ m) (hm : Measurable σ) :
    ∀ᵐ x ∂μ, ∀ᵐ y ∂conditional μ (joint_le hv le_rfl hm) x, σ y = σ x := by
  letI : Countable (samples Y) := (samples_countable Y).to_subtype
  have he (A : samples Y) := constant (μ := μ) (joint_le hv le_rfl hm)
    ((ind_meas (sample_meas A.2)).comp (measurable_proj V n σ))
  filter_upwards [ae_all_iff.mpr he] with x hx
  filter_upwards [ae_all_iff.mpr hx] with y hy
  have hall : ∀ A : Set Y, MeasurableSet A → (σ y ∈ A ↔ σ x ∈ A) := by
    refine MeasurableSpace.induction_on_inter (m := n) (C := fun A _ => σ y ∈ A ↔ σ x ∈ A)
      samples_generate.symm (samples_pi Y) Iff.rfl ?_ ?_ ?_
    · intro A ha
      have h := hy ⟨A,ha⟩
      change ind A (σ y) = ind A (σ x) at h
      by_cases h₁ : σ y ∈ A <;> by_cases h₂ : σ x ∈ A <;> simp [ind,h₁,h₂] at h ⊢
    · exact fun _ _ h => not_congr h
    intro s _ _ ih
    simp only [mem_iUnion,ih]
  exact (hall {σ x} (measurableSet_singleton _)).mpr rfl

variable {ν : Measure Y} [IsProbabilityMeasure ν]
  {π : X → Y} {T : Action μ}

theorem refine_component (T : Action μ)
    (hv : V ≤ m) (hle : invariants T ≤ V) (hu : U ≤ n)
    (hp : MeasurePreserving π μ ν) (hm : Measurable[V,U] π) (hσ : Measurable σ)
    (hl : PreservesLaw μ ν π (joint V n σ) U) :
    ∀ᵐ x ∂μ, MeasurePreserving π (component T x) ν →
      PreservesLaw (component T x) ν π (joint (fixed (component T x) (conditional μ hv)) n σ) U := by
  have hV := joint_le hv le_rfl hσ
  have hv' := base_le V n σ
  have hI := invariants_le T
  have hproj := project_kernel hV hu hp (hm.mono hv' le_rfl) hl
  filter_upwards [tower (μ := μ) hI hv hle,tower (μ := μ) hI hV (hle.trans hv'),
    passes hI (tower (μ := μ) hv hV hv'),passes hI hproj,
    passes hI (adjoin_coordinate (μ := μ) hv hσ)] with x hk hl' he hp' hd hpx
  have hmeas : Measurable[fixed (component T x) (conditional μ hV),n] σ := by
    intro A ha
    refine ⟨hσ ha,?_⟩
    filter_upwards [hd] with y hy
    filter_upwards [hy] with z hz
    simp only [mem_preimage,hz]
  exact (preserves_fixed hu hl' hpx hp').restrict_base
    (joint_le (m := fixed (component T x) (conditional μ hV)) (fixed_mono hk hl' he) le_rfl hmeas)

end Pythagorean.Components

