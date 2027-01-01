import Pythagorean.JointEndpoints
import Pythagorean.JointModels
import Pythagorean.JointWindow

/-!
# Approximate invariance of the pretentious first-leg model under dilation
-/

noncomputable section

namespace Pythagorean.Joint

open Sieve Successive Spectrum Filter Concentration
open scoped Topology

variable {i : Five} {p : ℕ} {χ η : D →* Circle} {z : Five → Circle} {ε : ℝ}

namespace Move

variable (h : Move i p)

theorem estimate (x : Sample i) (hx : h.Good x)
    (ha : ‖(η (posNat p):ℂ) * η (legOne (shape i x)) - η (legOne (shape i (h.perm x)))‖ < ε) :
    ‖(χ (posNat p):ℂ) * low χ η z i x - low χ η z i (h.perm x)‖ < ε := by
  have he : χ (posNat p) * low χ η z i x =
      (pool i).lowProduct (h.perm x).1.2 (χ/η) *
        (η (posNat p) * η (legOne (shape i x))) * z i := by
    rw [h.good_low hx,low,MonoidHom.div_apply]
    have ht := div_mul_cancel (χ (posNat p)) (η (posNat p))
    conv_lhs => lhs; rw [← ht]
    ac_rfl
  rw [← Circle.coe_mul,he,low]
  simp only [Circle.coe_mul]
  rw [← sub_mul,← mul_sub,norm_mul,norm_mul,Circle.norm_coe,Circle.norm_coe,one_mul,mul_one]
  exact ha

theorem average_bound (χ : D →* Circle) (a : Phase) (he : 0 < ε)
    (ha : ∀ x, h.Good x → ‖(χ (posNat p):ℂ) * a i x - a i (h.perm x)‖ < ε) :
    ‖((χ (posNat p):ℂ)-1) * cmean (fun x => (a i x:ℂ))‖ ≤
      ε + 2 * (1 / ((i.1:ℝ)+1) + 1 / ((pool i).R:ℝ)) := by
  have hm : cmean (fun x => (a i (h.perm x):ℂ)) = cmean (fun x => (a i x:ℂ)) := by
    rw [cmean,cmean]
    exact congrArg (· / (Fintype.card (Sample i):ℂ))
      (Equiv.sum_comp h.perm (fun x => (a i x:ℂ)))
  have hv (x : Sample i) : ‖(χ (posNat p):ℂ) * a i x - a i (h.perm x)‖ ≤ ε + 2*h.loss x := by
    by_cases hx : h.Good x
    · exact (ha x hx).le.trans (le_add_of_nonneg_right (by have := h.loss_nonneg x; positivity))
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul,Circle.norm_coe,Circle.norm_coe,Circle.norm_coe]
    linarith [h.lost hx]
  have hb := (Cube.norm_mean _).trans (avg_mono hv)
  rw [mean_sub,mean_mul,hm,avg_add,avg_const,avg_mul,h.loss_mean] at hb
  rwa [sub_mul,one_mul]

end Move

theorem eventually_dilate (hp : p.Prime) (hη : LocalCharacter η) (χ : D →* Circle)
    (z : Five → Circle) (hε : 0 < ε) :
    ∀ᶠ i in five, ‖((χ (posNat p):ℂ)-1) * cmean (fun x => (low χ η z i x:ℂ))‖ < ε := by
  obtain ⟨B,hB⟩ := exists_nat_gt (8/ε)
  have hb : ∀ n : ℕ, B ≤ n → 1/((n:ℝ)+1) < ε/8 := by
    intro n hn
    have hh := hB.trans_le (Nat.cast_le.mpr hn)
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith [(div_lt_iff₀ hε).mp hh]
  have hw : ∀ᶠ i in five, p ≤ i.1 ∧ p ≤ (pool i).R ∧ B ≤ i.1 ∧ B+1 ≤ (pool i).R := by
    apply eventually_curry_iff.mpr
    filter_upwards [eventually_ge_atTop p,eventually_ge_atTop B] with l hl hl'
    apply eventually_curry_iff.mpr
    filter_upwards [eventually_ge_atTop p,eventually_ge_atTop B] with r hr hr'
    exact Eventually.of_forall fun t => ⟨hl,by change p ≤ r+7; omega,hl',by change B+1 ≤ r+7; omega⟩
  filter_upwards [hw,first_local_shift hη (half_pos hε)] with i hi hs
  obtain ⟨hl,hr,hl',hr'⟩ := hi
  let h : Move i p := ⟨hp,hl,hr⟩
  refine (h.average_bound χ (low χ η z) (half_pos hε) fun x hx =>
    h.estimate x hx (hs p hp.pos x _ (h.good_angle hx) (h.good_residues hx))).trans_lt ?_
  have h₁ := hb _ hl'
  have h₂ : 1 / ((pool i).R:ℝ) < ε/8 := by
    have hx : (B:ℝ)+1 ≤ (pool i).R := by exact_mod_cast hr'
    exact lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) hx) (hb B le_rfl)
  linarith

end Pythagorean.Joint

