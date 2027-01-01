import Pythagorean.TransitionDensity

/-!
# Each normalized bounded row represents a nonzero Hilbert vector
-/

noncomputable section

namespace Pythagorean.Cross

open MeasureTheory Filter Set
open scoped ENNReal InnerProductSpace InnerProduct ComplexConjugate

variable {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X]
  {σ : Measure Ω} {μ : Measure X} [SigmaFinite μ] {a b : Ω → X} {C : ℝ≥0∞}


namespace Density

theorem vector_exists {r : X → ℝ≥0∞} (hr : Measurable r) (hc : C ≠ ∞)
    (hb : ∀ᵐ x ∂μ, r x ≤ C) (he : (∫⁻ x, r x ∂μ) = 1) :
    ∃ v : Space μ, v ≠ 0 ∧ ∀ f : Space μ, ⟪v,f⟫_ℂ = ∫ x, (r x).toReal • f x ∂μ := by
  let g : X → ℂ := fun x => (r x).toReal
  have hm : Measurable g := Complex.continuous_ofReal.measurable.comp hr.ennreal_toReal
  have hi := integrable_toReal_of_lintegral_ne_top hr.aemeasurable (by rw [he]; exact ENNReal.one_ne_top)
  have hg : MemLp g 2 μ := by
    rw [memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable]
    refine (hi.const_mul C.toReal).mono' (hm.norm.pow_const 2).aestronglyMeasurable ?_
    filter_upwards [hb] with x hx
    simp only [g,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ENNReal.toReal_nonneg,
      sq,abs_mul]
    exact mul_le_mul_of_nonneg_right (ENNReal.toReal_mono hc hx) ENNReal.toReal_nonneg
  refine ⟨hg.toLp g,?_,?_⟩
  · intro hz
    have hu := hg.coeFn_toLp
    rw [hz] at hu
    have ht : r =ᵐ[μ] 0 := by
      filter_upwards [hu,Lp.coeFn_zero ℂ 2 μ,hb] with x hx hy h
      have ha : (r x).toReal = 0 := by
        apply Complex.ofReal_eq_zero.mp
        exact hx.symm.trans hy
      exact ((ENNReal.toReal_eq_zero_iff _).mp ha).resolve_right (ne_top_of_le_ne_top hc h)
    rw [lintegral_congr_ae ht] at he
    simp only [Pi.zero_apply,lintegral_zero] at he
    exact zero_ne_one he
  intro f
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hg.coeFn_toLp] with x hx
  rw [RCLike.inner_apply',hx]
  simp [g,Complex.real_smul]

theorem vector_rows (d : Density σ μ a b C) :
    ∀ᵐ x ∂μ, ∃ v : Space μ, v ≠ 0 ∧ ∀ f : Space μ,
      ⟪v,f⟫_ℂ = ∫ y, (derivative σ μ a b (x,y)).toReal • f y ∂μ := by
  filter_upwards [d.mass,Measure.ae_ae_of_ae_prod d.bound] with x hx hy
  exact vector_exists (der_meas.comp measurable_prodMk_left) d.finite hy hx

end Density
end Pythagorean.Cross

