import Pythagorean.CrossLink

/-!
# Testing an exact line through the other two coordinates

For an exact line the coefficient of an event average factors
as an inner product in each of two independent coordinates.
-/

noncomputable section

namespace Pythagorean.Cross

open MeasureTheory ProbabilityTheory Filter Set Components MeasurableSpace
open scoped InnerProductSpace InnerProduct ComplexConjugate ProbabilityTheory

variable {X : Type} [m : MeasurableSpace X] [StandardBorelSpace X]
  {π₀ : Measure (Three X)} [IsProbabilityMeasure π₀]
  {b : Position → Measure X} [∀ i, IsProbabilityMeasure (b i)]

open Lines ContinuousLinearMap

set_option maxHeartbeats 800000 in
theorem relation_block (p : Pairs π₀ b) (a : Components.Order)
    {h χ θ : X → Circle} (hh : Measurable h) (hχ : Measurable χ) (hθ : Measurable θ)
    (he : ∀ᵐ t ∂π₀, χ (a.j.view t) = h (a.i.view t) * θ (a.k.view t))
    (v : Space (b a.i)) (S : Events X) :
    ⟪circ (b a.j) hχ,(expansion p a.outside).block S v⟫_ℂ =
      ⟪circ (b a.i) hh,v⟫_ℂ * ⟪circ (b a.k) hθ,event (b a.k) S.property⟫_ℂ := by
  let hp := p a.i a.k a.ik
  rw [← tensor_inner,← lift_inner hp]
  change ⟪circ (b a.j) hχ,block (p.marginal a.j) (p.marginal a.i)
    ((view_meas a.k) S.property) v⟫_ℂ = _
  rw [block_inner,← integral_indicator ((view_meas a.k) S.property),L2.inner_def]
  apply integral_congr_ae
  filter_upwards [tensor_at hp (circ (b a.i) hh) (event (b a.k) S.property),
    tensor_at hp v (circ (b a.k) hθ),he,
    (p.marginal a.i).quasiMeasurePreserving.ae (circ_apply hh),
    (p.marginal a.j).quasiMeasurePreserving.ae (circ_apply hχ),
    (p.marginal a.k).quasiMeasurePreserving.ae (circ_apply hθ),
    (p.marginal a.k).quasiMeasurePreserving.ae (event_apply S.property)]
    with t h₁ h₂ h₃ h₄ h₅ h₆ h₇
  by_cases ht : a.k.view t ∈ S.val
  · simp only [coeff,h₁,h₂,h₄,h₅,h₆,h₇,h₃,RCLike.inner_apply',Circle.coe_mul,
      Set.indicator_of_mem ht,Set.indicator_of_mem (show t ∈ a.k.view ⁻¹' S.val from ht),
      map_one,mul_one,map_mul]
    ring
  simp [ht,h₁,h₂,h₇]

theorem relation_orthogonal (p : Pairs π₀ b) (a : Components.Order)
    {h χ : X → Circle} (he : RelationAt π₀ a h χ) {v : Space (b a.i)}
    (hv : ⟪circ (b a.i) he.1,v⟫_ℂ = 0) :
    ∀ᵐ y ∂b a.k, ⟪circ (b a.j) he.2.1,transition π₀ b a.outside y v⟫_ℂ = 0 := by
  apply (expansion p a.outside).zero
  intro S
  obtain ⟨θ,hθ,h₁⟩ := he.2.2
  exact (relation_block p a he.1 he.2.1 hθ h₁ v S).trans (by rw [hv,zero_mul])

theorem relation_active (p : Pairs π₀ b) (a : Components.Order)
    {h χ : X → Circle} (he : RelationAt π₀ a h χ) :
    circ (b a.i) he.1 ∈ active (b a.k) (rev (transition π₀ b a.outside)) := by
  refine ((silent (b a.k) (rev (transition π₀ b a.outside))).mem_orthogonal' _).mpr ?_
  intro v hv
  change ∀ᵐ y ∂b a.k, (((transition π₀ b a.outside y)†)†) v = 0 at hv
  simp only [adjoint_adjoint] at hv
  obtain ⟨θ,hθ,h₁⟩ := he.2.2
  let w := circ (b a.k) hθ
  have hw : w = 0 → False := by
    intro hz
    have haa : ⇑w =ᵐ[b a.k] (0 : X → ℂ) := by rw [hz]; exact Lp.coeFn_zero ℂ 2 (b a.k)
    obtain ⟨t,ht,ht'⟩ := ((circ_apply (μ := b a.k) hθ).and haa).exists
    exact Circle.coe_ne_zero _ (ht.symm.trans ht')
  by_contra hne
  apply hw
  apply detect
  intro S
  rw [inner_zero_right]
  have hn : ⟪circ (b a.i) he.1,v⟫_ℂ * ⟪w,event (b a.k) S.property⟫_ℂ = 0 := by
    refine (relation_block p a he.1 he.2.1 hθ h₁ v S).symm.trans ?_
    refine ((expansion p a.outside).mean S (circ (b a.j) he.2.1) v).trans ?_
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_of_ae hv] with y hy
    rw [hy,inner_zero_right,Pi.zero_apply]
  exact inner_eq_zero_symm.mp ((mul_eq_zero.mp hn).resolve_left hne)

end Pythagorean.Cross

