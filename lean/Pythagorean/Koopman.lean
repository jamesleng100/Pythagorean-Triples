import Pythagorean.Unitary

/-!
# Koopman representation and indicator vectors of measurable events
-/

noncomputable section

namespace Pythagorean

open MeasureTheory Set
open scoped ENNReal InnerProductSpace

variable {X : Type} [MeasurableSpace X] {μ : Measure X}

namespace Action

def koopman (S : Action μ) : Spectrum.Unitary (Lp ℝ 2 μ) where
  T q := Lp.compMeasurePreservingₗᵢ ℝ (S.T q) (S.preserves q)
  one f := by
    apply Lp.ext
    exact (Lp.coeFn_compMeasurePreserving f (S.preserves 1)).trans
      (Filter.Eventually.of_forall fun x => congrArg f (S.one x))
  mul q r f := by
    apply Lp.ext
    refine (Lp.coeFn_compMeasurePreserving f (S.preserves (q*r))).trans ?_
    refine Filter.EventuallyEq.trans ?_
      (Lp.coeFn_compMeasurePreserving (Lp.compMeasurePreserving _ (S.preserves r) f)
        (S.preserves q)).symm
    filter_upwards [(S.preserves q).quasiMeasurePreserving.ae
      (Lp.coeFn_compMeasurePreserving f (S.preserves r))] with x hx
    simp only [Function.comp_apply,hx,mul_comm q r,S.mul]

theorem koopman_apply (S : Action μ) (q : D) (f : Lp ℝ 2 μ) :
    ⇑(S.koopman.T q f) =ᵐ[μ] f ∘ S.T q :=
  Lp.coeFn_compMeasurePreserving f (S.preserves q)

end Action

namespace Spectrum

variable [IsFiniteMeasure μ] {A B : Set X}

def event (μ : Measure X) [IsFiniteMeasure μ] {A : Set X} (ha : MeasurableSet A) : Lp ℝ 2 μ :=
  indicatorConstLp 2 ha (measure_ne_top μ A) (1:ℝ)

theorem event_apply (ha : MeasurableSet A) :
    ⇑(event μ ha) =ᵐ[μ] A.indicator (fun _ => (1:ℝ)) :=
  indicatorConstLp_coeFn _ _ _

theorem event_integral (ha : MeasurableSet A) (f : Lp ℝ 2 μ) :
    ⟪event μ ha,f⟫_ℝ = ∫ x in A, f x ∂μ :=
  L2.inner_indicatorConstLp_one ha (measure_ne_top μ A) f

theorem event_inner (ha : MeasurableSet A) (hb : MeasurableSet B) :
    ⟪event μ ha,event μ hb⟫_ℝ = μ.real (A ∩ B) :=
  L2.real_inner_indicatorConstLp_one_indicatorConstLp_one ha hb

end Spectrum

open Spectrum

theorem Action.koopman_indicator [IsFiniteMeasure μ] (S : Action μ) (q : D)
    {A : Set X} (ha : MeasurableSet A) :
    S.koopman.T q (event μ ha) = event μ ((S.preserves q).measurable ha) := by
  apply Lp.ext
  filter_upwards [S.koopman_apply q (event μ ha),
    (S.preserves q).quasiMeasurePreserving.ae (event_apply (μ := μ) ha),
    event_apply (μ := μ) ((S.preserves q).measurable ha)] with x h₁ h₂ h₃
  simp only [h₁,h₃,Function.comp_apply,h₂]
  by_cases hx : S.T q x ∈ A <;> simp [hx]

end Pythagorean
