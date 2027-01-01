import Pythagorean.CrossTensor

/-!
# Conditional centring in terms of the adjoint pullback
-/

noncomputable section

namespace Pythagorean.Cross

open MeasureTheory Filter Set ContinuousLinearMap
open scoped InnerProductSpace InnerProduct ComplexConjugate

variable {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
  {σ : Measure Ω} {μ : Measure X} {ν : Measure Y}
  {a : Ω → X} {b : Ω → Y}

variable {Z : Type} [MeasurableSpace Z] {η : Measure Z} {j : X → Z}

theorem lift_comp (hj : MeasurePreserving j μ η) (ha : MeasurePreserving a σ μ) (u : Space η) :
    lift (hj.comp ha) u = lift ha (lift hj u) := by
  apply Lp.ext
  exact (lift_apply (hj.comp ha) u).trans
    ((lift_apply ha (lift hj u)).trans (ha.quasiMeasurePreserving.ae (lift_apply hj u))).symm

theorem lift_congr {a' : Ω → X} (ha : MeasurePreserving a σ μ)
    (ha' : MeasurePreserving a' σ μ) (he : a = a') (u : Space μ) :
    lift ha u = lift ha' u := by subst a'; rfl

variable [IsProbabilityMeasure σ] [IsProbabilityMeasure μ]

theorem lift_project (ha : MeasurePreserving a σ μ) (u : Space μ) :
    ((lift ha)†) (lift ha u) = u := by
  have he (v : Space μ) : ⟪v,((lift ha)†) (lift ha u) - u⟫_ℂ = 0 := by
    rw [inner_sub_right,adjoint_inner_right,lift_inner,sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp (he _))

def event (μ : Measure X) [IsProbabilityMeasure μ] {A : Set X} (ha : MeasurableSet A) :
    Space μ := indicatorConstLp 2 ha (measure_ne_top μ A) (1:ℂ)

theorem event_apply {A : Set X} (ha : MeasurableSet A) :
    ⇑(event μ ha) =ᵐ[μ] A.indicator (fun _ => (1:ℂ)) := indicatorConstLp_coeFn

theorem lift_event (ha : MeasurePreserving a σ μ) {S : Set X} (hs : MeasurableSet S) :
    lift ha (event μ hs) = event σ (ha.measurable hs) := by
  apply Lp.ext
  filter_upwards [lift_apply ha (event μ hs),ha.quasiMeasurePreserving.ae (event_apply hs),
    event_apply (μ := σ) (ha.measurable hs)] with x h₁ h₂ h₃
  rw [h₁,h₃,Function.comp_apply,h₂]
  by_cases hh : a x ∈ S <;> simp [hh]

theorem event_integral {S : Set X} (hs : MeasurableSet S) (v : Space μ) :
    ⟪event μ hs,v⟫_ℂ = ∫ x in S, v x ∂μ :=
  L2.inner_indicatorConstLp_one hs (measure_ne_top μ S) v

theorem adjoint_integral (ha : MeasurePreserving a σ μ) {S : Set X} (hs : MeasurableSet S)
    (w : Space σ) :
    (∫ x in S, (((lift ha)†) w) x ∂μ) = ∫ t in a ⁻¹' S, w t ∂σ := by
  rw [← event_integral hs,adjoint_inner_right,lift_event,event_integral]

theorem adjoint_zero (ha : MeasurePreserving a σ μ) (w : Space σ) :
    ((lift ha)†) w = 0 ↔ ∀ S, MeasurableSet S → (∫ t in a ⁻¹' S, w t ∂σ) = 0 := by
  constructor
  · intro h S hs
    rw [← adjoint_integral ha hs,h]
    exact integral_eq_zero_of_ae (ae_restrict_of_ae (Lp.coeFn_zero ℂ 2 μ))
  intro h
  have hi := (Lp.memLp (((lift ha)†) w)).integrable fact_one_le_two_ennreal.elim
  apply Lp.ext
  refine EventuallyEq.trans ?_ (Lp.coeFn_zero ℂ 2 μ).symm
  apply hi.ae_eq_zero_of_forall_setIntegral_eq_zero
  intro S hs _
  rw [adjoint_integral ha hs,h S hs]

end Pythagorean.Cross

