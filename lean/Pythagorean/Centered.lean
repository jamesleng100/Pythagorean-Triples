import Pythagorean.Mixing

/-!
# Bounded centred tests are dense among integrable centred tests
-/

noncomputable section

namespace Pythagorean

open MeasureTheory Set Filter

variable {V : Type*} {W : MeasurableSpace V} [m : MeasurableSpace V]
  {ν : Measure V} [IsProbabilityMeasure ν] {f : V → ℝ}

theorem Centered.condExp_zero (hc : Centered ν W f) (hW : W ≤ m) (hf : Integrable f ν) :
    ν[f | W] =ᵐ[ν] (fun _ => (0:ℝ)) := by
  symm
  apply ae_eq_condExp_of_forall_setIntegral_eq hW hf
  · exact fun _ _ _ => (integrable_const _).integrableOn
  · intro A ha _
    rw [hc A ha, integral_zero]
  · exact stronglyMeasurable_const.aestronglyMeasurable

theorem Centered.approximate (hc : Centered ν W f) (hW : W ≤ m)
    (hf : Integrable f ν) {ε : ℝ} (he : 0 < ε) :
    ∃ g : V → ℝ, Integrable g ν ∧ Centered ν W g ∧
      (∃ L : ℝ, ∀ᵐ v ∂ν, |g v| ≤ L) ∧ (∫ v, ‖f v - g v‖ ∂ν) < ε := by
  obtain ⟨s,hs,hs'⟩ := simple_approximation hf (half_pos he)
  let p := ν[⇑s | W]
  have hi : Integrable p ν := integrable_condExp
  refine ⟨⇑s - p,hs.sub hi,?_,?_,?_⟩
  · intro A ha
    rw [integral_sub' hs.integrableOn hi.integrableOn]
    exact sub_eq_zero.mpr (setIntegral_condExp hW hs ha).symm
  · obtain ⟨L,hL⟩ := (s.finite_range.image (fun x : ℝ => |x|)).bddAbove
    have h : ∀ᵐ v ∂ν, |s v| ≤ L :=
      Eventually.of_forall fun v => hL (mem_image_of_mem _ (mem_range_self v))
    refine ⟨L+L,?_⟩
    filter_upwards [h, ae_bdd_abs_condExp_of_ae_bdd_abs (m := W) h] with v hv hw
    exact (abs_sub _ _).trans (add_le_add hv hw)
  · have hq : Integrable (fun v => ‖f v - s v‖) ν := (hf.sub hs).norm
    have hle : (∫ v, ‖p v‖ ∂ν) ≤ ∫ v, ‖f v - s v‖ ∂ν := by
      have hh : (∫ v, ‖p v‖ ∂ν) = ∫ v, ‖(ν[f - ⇑s | W]) v‖ ∂ν := by
        apply integral_congr_ae
        filter_upwards [hc.condExp_zero hW hf, condExp_sub hf hs W] with v hv hv'
        rw [hv',Pi.sub_apply,hv,zero_sub,norm_neg]
      exact hh.trans_le (integral_norm_condExp_le _)
    have hb : (∫ v, ‖f v - (⇑s - p) v‖ ∂ν) ≤ ∫ v, ‖f v - s v‖ + ‖p v‖ ∂ν := by
      refine integral_mono (hf.sub (hs.sub hi)).norm (hq.add hi.norm) (fun v => ?_)
      change ‖f v - (s v - p v)‖ ≤ ‖f v - s v‖ + ‖p v‖
      rw [show f v - (s v - p v) = f v - s v + p v by ring]
      exact norm_add_le _ _
    rw [integral_add hq hi.norm] at hb
    simp only [Pi.sub_apply] at hb ⊢
    linarith

end Pythagorean

