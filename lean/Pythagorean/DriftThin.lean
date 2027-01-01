import Pythagorean.DriftLift

/-!
# Uniqueness of the logarithmic power modulo small prime errors
-/

noncomputable section

namespace Pythagorean.Drift

open Concentration Real Finset

def thin : Subgroup Phase where
  carrier := {χ | ∀ ε : ℝ, 0 < ε → ∃ B : Set ℕ, Sparse B ∧
    ∀ p : ℕ, p.Prime → p ∉ B → ‖(χ (posNat p):ℂ)-1‖ < ε}
  one_mem' := by
    intro ε he
    refine ⟨∅,?_,fun p _ _ => by simpa using he⟩
    intro δ hd
    refine ⟨0,fun s hs => ?_⟩
    have hh : s = ∅ := Finset.eq_empty_iff_forall_notMem.mpr <| fun p hp => (hs p hp).2.1
    simpa [hh] using hd
  mul_mem' := by
    intro χ ψ hx hy ε he
    obtain ⟨B,hb,hx⟩ := hx _ (half_pos he)
    obtain ⟨C,hc,hy⟩ := hy _ (half_pos he)
    refine ⟨B ∪ C,hb.union hc,fun p hp hh => ?_⟩
    have h₁ := hx p hp (fun h => hh (Or.inl h))
    have h₂ := hy p hp (fun h => hh (Or.inr h))
    rw [MonoidHom.mul_apply,Circle.coe_mul]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (ψ (posNat p):ℂ) _).trans_lt ?_
    rw [← sub_one_mul,norm_mul,Circle.norm_coe,mul_one]
    linarith only [h₁,h₂]
  inv_mem' := by
    intro χ hx ε he
    obtain ⟨B,hb,hx⟩ := hx _ he
    refine ⟨B,hb,fun p hp hh => ?_⟩
    have ht := hx p hp hh
    rw [MonoidHom.inv_apply,Circle.coe_inv_eq_conj]
    simpa using (show ‖starRingEnd ℂ ((χ (posNat p):ℂ)-1)‖ < ε by simpa using ht)

variable {ι : Type}

theorem signal_thin (d : Signal.Data ι) (h : d.value 0 ≠ 0) :
    d.χ / d.archPhase h ∈ thin := by
  intro ε he
  have hp := norm_pos_iff.mpr h
  refine ⟨_,d.sparse_deviation 0 (mul_pos he hp),fun p hpr hh => ?_⟩
  have hx := d.good 0 hh
  rw [d.deviation_eq h hpr.pos,norm_mul] at hx
  exact lt_of_mul_lt_mul_right hx hp.le

theorem stable_power {t : ℝ} (ht : power t ∈ thin) :
    Signal.Stable (fun x => wave (t*x) / (↑(|t|+1:ℝ):ℂ)) := by
  have hp : 0 < |t|+1 := by positivity
  constructor
  · intro x y
    rw [← sub_div,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,div_le_iff₀ hp]
    refine (arc_upper _ _).trans ?_
    rw [← mul_sub,abs_mul]
    nlinarith [abs_nonneg (x-y),mul_nonneg (abs_nonneg t) (abs_nonneg (x-y))]
  intro x ε he
  obtain ⟨B,hB,hh⟩ := ht _ he
  intro δ hd
  obtain ⟨Y,hY⟩ := hB δ hd
  refine ⟨Y,fun s hs => hY s fun p hmem => ?_⟩
  obtain ⟨hpr,hw,hy⟩ := hs p hmem
  refine ⟨hpr,?_,hy⟩
  by_contra hb
  have hs' := hh p hpr hb
  rw [power_nat t hpr.pos] at hs'
  have hid : wave (t*x) - wave (t*(x-log p)) =
      (wave (t*log p)-1) * wave (t*(x-log p)) := by
    rw [sub_mul,one_mul,← wave_add,show t*log p + t*(x-log p) = t*x by ring]
  change ε ≤ ‖wave (t*x) / (↑(|t|+1:ℝ):ℂ) - wave (t*(x-log p)) / (↑(|t|+1:ℝ):ℂ)‖ at hw
  rw [← sub_div,hid,norm_div,norm_mul,wave_norm,mul_one,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos hp,le_div_iff₀ hp] at hw
  exact hs'.not_ge ((le_mul_of_one_le_right he.le (by simp)).trans hw)

theorem power_thin {t : ℝ} (ht : power t ∈ thin) : t = 0 := by
  by_contra hn
  have hp : (↑(|t|+1:ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hh := (stable_power ht).constant 0 (1/t)
  rw [show t*(1/t) = 1 by field_simp,mul_zero] at hh
  have ht' := congrArg (fun z : ℂ => z * (↑(|t|+1:ℝ):ℂ)) hh
  simp only [div_mul_cancel₀ _ hp] at ht'
  have he : Circle.exp 1 = Circle.exp 0 := Subtype.ext ht'
  have hi := Circle.exp_injOn_Icc (a := -1) (b := 1) (by linarith [Real.pi_gt_three])
  exact one_ne_zero (hi (by norm_num) (by norm_num) he)

end Pythagorean.Drift

