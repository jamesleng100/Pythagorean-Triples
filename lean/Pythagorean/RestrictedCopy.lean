import Pythagorean.CopyFactor

/-!
# Which submeasures retain the conditional law?

After restricting a joining to a block and projecting to one slot we
obtain a measure bounded by the original marginal. For the relative
copy, testing the centred indicators of the new point against sets in
the old point suffices to recognize this measure.
-/

noncomputable section

namespace Pythagorean.Copy

open ProbabilityTheory MeasureTheory Set Filter
open scoped ProbabilityTheory ENNReal

variable {R Y : Type*} {U : MeasurableSpace Y} [m : MeasurableSpace R]
  [n : MeasurableSpace Y] [StandardBorelSpace Y]
  {η : Measure R} {μ : Measure Y} [IsProbabilityMeasure η] [IsProbabilityMeasure μ]
  {π : R → Y} {l : Measure (R × Y)}

theorem Base.fst_le (h : Base η μ π U) (hl : l ≤ h.law) : l.fst ≤ η :=
  (Measure.fst_mono hl).trans_eq h.first.map_eq

theorem Base.rectangular (h : Base η μ π U) [IsFiniteMeasure l] (hl : l ≤ h.law)
    (ht : ∀ A : Set R, MeasurableSet A → ∀ f : Y → ℝ, Integrable f μ → Centered μ U f →
      (∫ v in Prod.fst ⁻¹' A, f v.2 ∂l) = 0) :
    l = l.fst ⊗ₘ h.kernel := by
  refine Measure.ext_prod ?_
  intro A B ha hb
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  change l.real _ = (l.fst ⊗ₘ h.kernel).real _
  let f := B.indicator (fun _ => (1:ℝ))
  let p := μ[f | U]
  have hf : Integrable f μ := (integrable_const _).indicator hb
  have hp : Integrable p μ := integrable_condExp
  have hh : Centered μ U (f - p) := by
    intro E he
    rw [integral_sub' hf.integrableOn hp.integrableOn]
    exact sub_eq_zero.mpr (setIntegral_condExp h.le hf he).symm
  have he := ht A ha _ (hf.sub hp) hh
  have hi {g : Y → ℝ} (hg : Integrable g μ) : Integrable (fun v => g v.2) l :=
    (h.second.integrable_comp_of_integrable hg).mono_measure hl
  simp only [Pi.sub_apply] at he
  rw [integral_sub (hi hf).integrableOn (hi hp).integrableOn] at he
  have hc : IntegrableOn (fun _ : R × Y => (1:ℝ)) (A ×ˢ B) (l.fst ⊗ₘ h.kernel) :=
    (integrable_const _).integrableOn
  have hk := Measure.setIntegral_compProd ha hb hc
  rw [setIntegral_const,smul_eq_mul,mul_one] at hk
  have hleft : (∫ v in Prod.fst ⁻¹' A, f v.2 ∂l) = l.real (A ×ˢ B) := by
    have heq : (fun v : R × Y => f v.2) =
        (Prod.snd ⁻¹' B).indicator (fun _ => (1:ℝ)) := by
      funext v
      by_cases hv : v.2 ∈ B <;> simp [f,hv]
    rw [heq,setIntegral_indicator (measurable_snd hb),setIntegral_const,smul_eq_mul,mul_one]
    rfl
  have hm : Measurable[U,inferInstance] p := stronglyMeasurable_condExp.measurable
  have hg : Measurable (p ∘ π) := hm.comp h.measurable
  refine hleft.symm.trans ((sub_eq_zero.mp he).trans (Eq.trans ?_ hk.symm))
  trans ∫ w in A, (p ∘ π) w ∂l.fst
  · rw [show l.fst = l.map Prod.fst from rfl,
      setIntegral_map ha hg.aestronglyMeasurable measurable_fst.aemeasurable]
    exact integral_congr_ae (ae_restrict_of_ae (ae_mono hl (h.same_code hm)))
  · apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae (ae_mono (h.fst_le hl) (h.kernel_integral hf))] with w hw
    exact hw.symm.trans (integral_indicator hb)

theorem Base.centered_fibre (h : Base η μ π U) {g : R × Y → ℝ}
    (hg : Integrable g h.law) (hc : Centered h.law (factor R U) g) :
    ∀ᵐ w ∂η, (∫ y, g (w,y) ∂h.kernel w) = 0 := by
  have hi : Integrable (fun w => ∫ y, g (w,y) ∂h.kernel w) η := by
    change Integrable g ((Kernel.const Unit η ⊗ₖ Kernel.prodMkLeft Unit h.kernel) ()) at hg
    exact hg.integral_compProd
  apply hi.ae_eq_zero_of_forall_setIntegral_eq_zero
  intro A ha _
  have he := hc _ (first_measurable ha)
  rw [show (Prod.fst ⁻¹' A : Set (R × Y)) = A ×ˢ univ by ext; simp] at he
  have hgi : IntegrableOn g (A ×ˢ univ) (η ⊗ₘ h.kernel) := hg.integrableOn
  rw [Base.law, Measure.setIntegral_compProd ha MeasurableSet.univ hgi] at he
  simpa only [setIntegral_univ] using he

theorem Base.test_all (h : Base η μ π U) [IsFiniteMeasure l] (hl : l ≤ h.law)
    (ht : ∀ A : Set R, MeasurableSet A → ∀ f : Y → ℝ, Integrable f μ → Centered μ U f →
      (∫ v in Prod.fst ⁻¹' A, f v.2 ∂l) = 0)
    {g : R × Y → ℝ} (hg : Integrable g h.law) (hc : Centered h.law (factor R U) g) :
    (∫ v, g v ∂l) = 0 := by
  have he := h.rectangular hl ht
  have hi : Integrable g (l.fst ⊗ₘ h.kernel) := by rw [← he]; exact hg.mono_measure hl
  rw [he, Measure.integral_compProd hi]
  exact integral_eq_zero_of_ae (ae_mono (h.fst_le hl) (h.centered_fibre hg hc))

end Pythagorean.Copy
