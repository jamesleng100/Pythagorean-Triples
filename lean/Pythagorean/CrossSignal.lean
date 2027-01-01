import Pythagorean.CrossAlternative

/-!
# A matched pair has a nonzero coefficient through the third coordinate
-/

noncomputable section

namespace Pythagorean.Cross

open MeasureTheory ProbabilityTheory Filter Set Components MeasurableSpace
open scoped InnerProductSpace InnerProduct ComplexConjugate ProbabilityTheory

variable {X : Type} [m : MeasurableSpace X] [StandardBorelSpace X]
  {π₀ : Measure (Three X)} [IsProbabilityMeasure π₀]
  {b : Position → Measure X} [∀ i, IsProbabilityMeasure (b i)]

open Lines ContinuousLinearMap


variable {a : Components.Order} {h χ : X → Circle}

theorem circ_ne_zero (μ : Measure X) [IsProbabilityMeasure μ] (hh : Measurable h) :
    circ μ hh ≠ 0 := by
  intro he
  have hz := circ_apply (μ := μ) hh
  rw [he] at hz
  obtain ⟨t,ht,ht'⟩ := (hz.and (Lp.coeFn_zero ℂ 2 μ)).exists
  exact (h t).coe_ne_zero (ht.symm.trans ht')

theorem relation_signal (p : Pairs π₀ b) (a : Components.Order) (e : RelationAt π₀ a h χ) :
    ¬ (∀ᵐ y ∂b a.k, ⟪circ (b a.j) e.2.1,transition π₀ b a.outside y (circ (b a.i) e.1)⟫_ℂ = 0) := by
  intro hv
  obtain ⟨θ,hθ,h₁⟩ := e.2.2
  apply circ_ne_zero (b a.k) hθ
  apply detect
  intro S
  rw [inner_zero_right]
  have hn : ⟪circ (b a.i) e.1,circ (b a.i) e.1⟫_ℂ *
      ⟪circ (b a.k) hθ,event (b a.k) S.property⟫_ℂ = 0 := by
    refine (relation_block p a e.1 e.2.1 hθ h₁ (circ (b a.i) e.1) S).symm.trans ?_
    refine ((expansion p a.outside).mean S (circ (b a.j) e.2.1) (circ (b a.i) e.1)).trans ?_
    exact integral_eq_zero_of_ae (ae_restrict_of_ae hv)
  exact inner_eq_zero_symm.mp ((mul_eq_zero.mp hn).resolve_left
    (inner_self_ne_zero.mpr (circ_ne_zero (b a.i) e.1)))

theorem RelationAt.reverse (e : RelationAt π₀ a h χ) : RelationAt π₀ a.first χ h := by
  obtain ⟨hh,hχ,θ,hθ,h₁⟩ := e
  refine ⟨hχ,hh,fun x => (θ x)⁻¹,hθ.inv,?_⟩
  filter_upwards [h₁] with t ht
  change h (a.i.view t) = χ (a.j.view t) * (θ (a.k.view t))⁻¹
  rw [ht,mul_inv_cancel_right]

theorem Exact.inv (e : Exact π₀ a h) : Exact π₀ a (fun x => (h x)⁻¹) := by
  obtain ⟨g,h₁,h₂,θ,hθ,he⟩ := e
  refine ⟨fun x => (g x)⁻¹,h₁.inv,h₂.inv,fun x => (θ x)⁻¹,hθ.inv,?_⟩
  filter_upwards [he] with t ht
  rw [ht,mul_inv_rev,mul_comm]

end Pythagorean.Cross

