import Pythagorean.LocalChanges
import Pythagorean.LocalLimit
import Pythagorean.MiddleControl

/-!
# Removing the locally continuous comparison character
-/

noncomputable section

namespace Pythagorean.Sieve

open Filter Successive Spectrum
open scoped Topology

variable {χ ψ : D →* Circle}

theorem remove_local (χ : D →* Circle) (h : LocalCharacter ψ) :
    Tendsto (fun i => (weights i).complex (fun a => (χ (legTwo a):ℂ)) -
      (weights i).complex (fun a => ((χ / ψ) (legTwo a):ℂ))) five (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨d,e,hd,hh⟩ := h (ε/2) (half_pos hε)
  apply eventually_curry_iff.mpr
  filter_upwards [eventually_ge_atTop e] with l hl
  apply eventually_curry_iff.mpr
  filter_upwards [eventually_ge_atTop d] with r hr
  filter_upwards with t
  obtain ⟨k,y,n⟩ := t
  let w := weights (l,r,k,y,n)
  let f := fun a => (χ (legTwo a):ℂ) - ((χ / ψ) (legTwo a):ℂ)
  have hf (a : Param) (ha : a ∈ w.shapes) : ‖f a‖ ≤ ε/2 := by
    have he : (χ (legTwo a):ℂ) = ((χ / ψ) (legTwo a):ℂ) * (ψ (legTwo a):ℂ) := by
      rw [← Circle.coe_mul,MonoidHom.div_apply,div_mul_cancel]
    unfold f
    rw [he,← mul_sub_one,norm_mul,Circle.norm_coe,one_mul]
    exact (hh _ _ (shapes_local hd hr hl k y n a ha)).le
  have hm : w.mean (fun a => ‖f a‖) ≤ ε/2 := by
    refine le_trans ?_ (w.mean_const (ε/2)).le
    exact Finset.sum_le_sum fun a ha =>
      mul_le_mul_of_nonneg_left (hf a ha) ENNReal.toReal_nonneg
  rw [dist_zero_right,← Weights.complex_sub]
  exact ((w.complex_mono f).trans hm).trans_lt (half_lt_self hε)

theorem nonlocal_cancel (hn : ¬LocalCharacter χ) (hl : LocalCharacter ψ)
    (hc : Concentrates (χ / ψ)) :
    Tendsto (fun i => (weights i).complex fun a => (χ (legTwo a):ℂ)) five (𝓝 0) := by
  have hh := (remove_local χ hl).add (hc.cancel (local_discrepancies hn hl))
  rw [zero_add] at hh
  exact hh.congr' (Eventually.of_forall fun i => sub_add_cancel _ _)

end Pythagorean.Sieve
