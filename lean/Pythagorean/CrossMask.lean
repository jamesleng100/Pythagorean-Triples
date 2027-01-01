import Pythagorean.CrossL2

/-!
# Testing a pair on a measurable part of a joining
-/

noncomputable section

namespace Pythagorean.Cross

open MeasureTheory Filter Set ContinuousLinearMap
open scoped InnerProductSpace InnerProduct ComplexConjugate

variable {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
  {σ : Measure Ω} {μ : Measure X} {ν : Measure Y}
  {a : Ω → X} {b : Ω → Y}

variable {S : Set Ω}

def masked (hs : MeasurableSet S) (u : Space σ) : Space σ :=
  ((Lp.memLp u).indicator hs).toLp _

theorem masked_apply (hs : MeasurableSet S) (u : Space σ) :
    ⇑(masked hs u) =ᵐ[σ] S.indicator (⇑u) :=
  ((Lp.memLp u).indicator hs).coeFn_toLp

def maskLinear (σ : Measure Ω) (hs : MeasurableSet S) : Space σ →ₗ[ℂ] Space σ where
  toFun := masked hs
  map_add' u v := by
    apply Lp.ext
    filter_upwards [masked_apply hs (u+v),masked_apply hs u,masked_apply hs v,Lp.coeFn_add u v,
      Lp.coeFn_add (masked hs u) (masked hs v)] with t h₁ h₂ h₃ h₄ h₅
    rw [h₁,h₅,Pi.add_apply,h₂,h₃]
    by_cases ht : t ∈ S
    · rw [indicator_of_mem ht,indicator_of_mem ht,indicator_of_mem ht]
      exact h₄
    rw [indicator_of_notMem ht,indicator_of_notMem ht,indicator_of_notMem ht,add_zero]
  map_smul' z u := by
    change masked hs (z • u) = z • masked hs u
    apply Lp.ext
    filter_upwards [masked_apply hs (z • u),masked_apply hs u,Lp.coeFn_smul z u,
      Lp.coeFn_smul z (masked hs u)] with t h₁ h₂ h₃ h₄
    by_cases ht : t ∈ S <;> simp [h₁,h₂,h₃,h₄,ht]

def mask (σ : Measure Ω) (hs : MeasurableSet S) : Space σ →L[ℂ] Space σ :=
  (maskLinear σ hs).mkContinuous 1 fun u => by
    rw [one_mul]
    change ‖masked hs u‖ ≤ ‖u‖
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [masked_apply hs u] with t ht
    by_cases he : t ∈ S <;> simp [ht,he]

theorem mask_apply (hs : MeasurableSet S) (u : Space σ) :
    ⇑(mask σ hs u) =ᵐ[σ] S.indicator (⇑u) := masked_apply hs u

theorem mask_inner (hs : MeasurableSet S) (u v : Space σ) :
    ⟪u,mask σ hs v⟫_ℂ = ∫ t in S, ⟪u t,v t⟫_ℂ ∂σ := by
  rw [L2.inner_def,← integral_indicator hs]
  apply integral_congr_ae
  filter_upwards [mask_apply hs v] with t ht
  by_cases he : t ∈ S <;> simp [he,ht]

def block (ha : MeasurePreserving a σ μ) (hb : MeasurePreserving b σ ν)
    (hs : MeasurableSet S) : Space ν →L[ℂ] Space μ :=
  (lift ha)† ∘L mask σ hs ∘L lift hb

theorem block_inner (ha : MeasurePreserving a σ μ) (hb : MeasurePreserving b σ ν)
    (hs : MeasurableSet S) (u : Space μ) (v : Space ν) :
    ⟪u,block ha hb hs v⟫_ℂ = ∫ t in S, coeff a b u v t ∂σ := by
  change ⟪u,((lift ha)†) (mask σ hs (lift hb v))⟫_ℂ = _
  rw [adjoint_inner_right,mask_inner]
  exact integral_congr_ae (ae_restrict_of_ae (coeff_ae ha hb u v))

end Pythagorean.Cross

