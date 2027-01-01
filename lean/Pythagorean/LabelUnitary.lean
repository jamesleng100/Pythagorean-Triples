import Pythagorean.TransitionRepresent
import Pythagorean.CrossProjection

/-!
# Deterministic motion of density vectors under symmetries of a coupling
-/

noncomputable section

namespace Pythagorean.Cross

open MeasureTheory Filter Set
open scoped ENNReal InnerProductSpace InnerProduct ComplexConjugate

variable {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X]
  {σ : Measure Ω} {μ : Measure X} [SigmaFinite μ] {a b : Ω → X} {C : ℝ≥0∞}


open ContinuousLinearMap TopologicalSpace

variable {t s : X → X} {T : Ω → Ω}

omit [SigmaFinite μ] in
theorem pull_inner (ha : MeasurePreserving a σ μ) (u v : Space μ) :
    ⟪lift ha u,lift ha v⟫_ℂ = ⟪u,v⟫_ℂ :=
  (Lp.compMeasurePreservingₗᵢ ℂ a ha).inner_map_map u v

theorem inverse_lift (ht : MeasurePreserving t μ μ) (hs : MeasurePreserving s μ μ)
    (he : ∀ᵐ x ∂μ, s (t x) = x) (f : Space μ) :
    lift ht (lift hs f) = f := by
  apply Lp.ext
  rw [← lift_comp]
  refine (lift_apply _ _).trans ?_
  filter_upwards [he] with x hx
  exact congrArg (fun y => f y) hx

theorem adjoint_lift (ht : MeasurePreserving t μ μ) (hs : MeasurePreserving s μ μ)
    (he : ∀ᵐ x ∂μ, s (t x) = x) : (lift ht)† = lift hs := by
  apply ContinuousLinearMap.ext
  intro f
  apply ext_inner_left ℂ
  intro g
  rw [adjoint_inner_right,← pull_inner ht g (lift hs f),inverse_lift ht hs he]

theorem operator_invariance (ha : MeasurePreserving a σ μ) (hb : MeasurePreserving b σ μ)
    (ht : MeasurePreserving t μ μ) (hs : MeasurePreserving s μ μ)
    (he : ∀ᵐ x ∂μ, s (t x) = x) (hT : MeasurePreserving T σ σ)
    (h₁ : ∀ w, a (T w) = t (a w)) (h₂ : ∀ w, b (T w) = t (b w)) (f : Space μ) :
    lift ht (markov ha hb f) = markov ha hb (lift ht f) := by
  have hu (u v : Space μ) : ⟪lift ht u,markov ha hb (lift ht v)⟫_ℂ =
      ⟪u,markov ha hb v⟫_ℂ := by
    rw [markov_inner,← lift_comp,← lift_comp,
      lift_congr (ht.comp ha) (ha.comp hT) (funext h₁).symm,
      lift_congr (ht.comp hb) (hb.comp hT) (funext h₂).symm,lift_comp ha hT,lift_comp hb hT,pull_inner hT,markov_inner]
  apply ext_inner_left ℂ
  intro g
  have hh := hu (lift hs g) f
  rw [inverse_lift ht hs he] at hh
  rw [hh,← adjoint_inner_left,adjoint_lift ht hs he]

theorem time_motion [SecondCountableTopology (Space μ)]
    (ha : MeasurePreserving a σ μ) (hb : MeasurePreserving b σ μ)
    {ψ : X → Space μ} (r : Represents μ (markov ha hb) ψ)
    (ht : MeasurePreserving t μ μ) (hs : MeasurePreserving s μ μ)
    (he : ∀ᵐ x ∂μ, s (t x) = x) (hT : MeasurePreserving T σ σ)
    (h₁ : ∀ w, a (T w) = t (a w)) (h₂ : ∀ w, b (T w) = t (b w)) :
    ∀ᵐ x ∂μ, ψ (t x) = lift hs (ψ x) := by
  rw [← adjoint_lift ht hs he]
  refine r.motion (MeasurePreserving.id μ) ht (lift ht) ?_
  intro f
  rw [← operator_invariance ha hb ht hs he hT h₁ h₂ f]
  exact (lift_apply ht _).symm

end Pythagorean.Cross

