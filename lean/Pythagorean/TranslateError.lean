import Pythagorean.ApproximateSets

/-!
# Replacing translates by approximate events
-/

noncomputable section

namespace Pythagorean.Relative

open Set MeasureTheory Filter
open scoped symmDiff

variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
  {μ : Measure X} {ρ : Measure Ω} [IsProbabilityMeasure ρ]
  {π : Ω → X} {S : Action μ} {T : Action ρ} {g : Ω → ℝ} {L : ℝ}

theorem integral_difference {A B : Set Ω} (ha : MeasurableSet A) (hb : MeasurableSet B)
    (hg : Integrable g ρ) (hl : 0 ≤ L) (hL : ∀ᵐ x ∂ρ, |g x| ≤ L) :
    |(∫ x in A, g x ∂ρ) - ∫ x in B, g x ∂ρ| ≤ L * ρ.real (A ∆ B) := by
  let f := fun x => A.indicator g x - B.indicator g x
  have he : (A ∆ B).indicator f = f := by
    funext x
    by_cases h : x ∈ A <;> by_cases h' : x ∈ B <;> simp [f,mem_symmDiff,h,h']
  have hi : (∫ x in A, g x ∂ρ) - (∫ x in B, g x ∂ρ) = ∫ x in A ∆ B, f x ∂ρ := by
    rw [← integral_indicator (ha.symmDiff hb),he, ← integral_indicator ha,
      ← integral_indicator hb,← integral_sub (hg.indicator ha) (hg.indicator hb)]
  rw [hi,← Real.norm_eq_abs]
  refine norm_setIntegral_le_of_norm_le_const_ae (measure_lt_top ρ _) (ae_restrict_of_ae ?_)
  filter_upwards [hL] with x hx
  by_cases h : x ∈ A <;> by_cases h' : x ∈ B <;> simp [f,h,h',hx,hl]

theorem translated_difference (hp : MeasurePreserving π ρ μ)
    (he : ∀ q, ∀ᵐ x ∂ρ, π (T.T q x) = S.T q (π x))
    {A B : Set X} (ha : MeasurableSet A) (hb : MeasurableSet B)
    (hg : Integrable g ρ) (hl : 0 ≤ L) (hL : ∀ᵐ x ∂ρ, |g x| ≤ L) (q : D) :
    |(∫ x in π ⁻¹' A, g x ∂ρ) - ∫ x in π ⁻¹' B, g (T.T q x) ∂ρ| ≤
      L * μ.real ((S.T q ⁻¹' A) ∆ B) := by
  let A' := S.T q ⁻¹' A
  have ha' : MeasurableSet A' := (S.preserves q).measurable ha
  have eq : T.T q ⁻¹' (π ⁻¹' A) =ᵐ[ρ] π ⁻¹' A' := by
    filter_upwards [he q] with x hx
    change (π (T.T q x) ∈ A) = (S.T q (π x) ∈ A)
    rw [hx]
  have h₁ : (∫ x in π ⁻¹' A, g x ∂ρ) = ∫ x in π ⁻¹' A', g (T.T q x) ∂ρ := by
    rw [← (T.preserves q).setIntegral_preimage_emb (T.embedding q)]
    exact setIntegral_congr_set eq
  have h₂ : ρ.real ((π ⁻¹' A') ∆ (π ⁻¹' B)) = μ.real (A' ∆ B) :=
    congrArg ENNReal.toReal (hp.measure_preimage (ha'.symmDiff hb).nullMeasurableSet)
  rw [h₁, ← h₂]
  exact integral_difference (hp.measurable ha') (hp.measurable hb)
    ((T.preserves q).integrable_comp_of_integrable hg) hl ((T.preserves q).quasiMeasurePreserving.ae hL)

end Pythagorean.Relative
