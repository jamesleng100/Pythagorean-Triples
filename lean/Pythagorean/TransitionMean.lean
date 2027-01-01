import Pythagorean.CrossSample

/-!
# Conditional integration of complex functions supported on one known event
-/

noncomputable section

namespace Pythagorean.Components

open MeasureTheory ProbabilityTheory Filter Set
open scoped ProbabilityTheory

variable {X : Type} {U : MeasurableSpace X} [m : MeasurableSpace X] [StandardBorelSpace X]
  {μ : Measure X} [IsProbabilityMeasure μ] (hu : U ≤ m)
  {S : Set X} (hS : MeasurableSet[U] S)

include hu hS

theorem known_event : ∀ᵐ x ∂μ, ∀ᵐ y ∂conditional μ hu x, y ∈ S ↔ x ∈ S :=
  (le_fixed μ hu _ hS).2

theorem mean_on {f g : X → ℂ} (hm : Measurable[U,inferInstance] f)
    (hf : IntegrableOn f S μ) (hg : IntegrableOn g S μ)
    (he : ∀ E, MeasurableSet[U] E → (∫ x in S ∩ E, f x ∂μ) = ∫ x in S ∩ E, g x ∂μ) :
    ∀ᵐ x ∂μ, x ∈ S → f x = ∫ y, g y ∂conditional μ hu x := by
  have hs := hu S hS
  have h₁ : Integrable (S.indicator f) μ := (integrable_indicator_iff hs).mpr hf
  have h₂ : Integrable (S.indicator g) μ := (integrable_indicator_iff hs).mpr hg
  have hh : S.indicator f =ᵐ[μ] μ[S.indicator g | U] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq hu h₂ (fun _ _ _ => h₁.integrableOn)
      ?_ (hm.indicator hS).stronglyMeasurable.aestronglyMeasurable
    intro E hE _
    rw [integral_indicator hs,integral_indicator hs,Measure.restrict_restrict hs]
    exact he E hE
  filter_upwards [hh,condExp_ae_eq_integral_condExpKernel hu h₂,known_event (μ := μ) hu hS]
    with x hx ht hy h
  rw [indicator_of_mem h] at hx
  rw [hx,ht,← value hu x]
  apply integral_congr_ae
  filter_upwards [hy] with y hz
  exact indicator_of_mem (hz.mpr h) _

theorem integral_on {f : X → ℂ} (hf : IntegrableOn f S μ) :
    (∫ x in S, f x ∂μ) = ∫ x in S, (∫ y, f y ∂conditional μ hu x) ∂μ := by
  have he : conditional μ hu ∘ₘ μ.restrict S = μ.restrict S :=
    stable_restriction (stationary hu) (le_fixed μ hu _ hS)
  have hi : Integrable f (conditional μ hu ∘ₘ μ.restrict S) := by rw [he]; exact hf
  change (∫ x, f x ∂(μ.restrict S)) = _
  conv_lhs => rw [← he]
  rw [Measure.comp_eq_comp_const_apply] at hi ⊢
  rw [Kernel.integral_comp hi,Kernel.const_apply]

end Pythagorean.Components

