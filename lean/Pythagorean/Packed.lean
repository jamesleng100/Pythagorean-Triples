import Pythagorean.SplitNorm

/-!
# A packing estimate for solutions of a congruence on a square grid
-/

noncomputable section

namespace Pythagorean.Concentration

open Finset
open scoped Classical

theorem packed {I J : Type} [Fintype I] [Fintype J] (P : I → Prop) (code : I → J)
    (h : ∀ x y, P x → P y → code x = code y → x = y) :
    avg (fun i => flag (P i)) ≤ (Fintype.card J:ℝ) / Fintype.card I := by
  have hs : Set.InjOn code (↑(univ.filter P) : Set I) := by
    intro x hx y hy
    exact h x y (mem_filter.mp hx).2 (mem_filter.mp hy).2
  have hh := card_le_univ ((univ.filter P).image code)
  rw [card_image_of_injOn hs] at hh
  rw [avg_flag]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hh) (Nat.cast_nonneg _)

variable {N p r : ℕ}

def gap (x y : ℕ) := (x-y) + (y-x)

theorem nat_gap {x y : Fin (N+1)} (hr : 0 < r) (h : chunk r x = chunk r y) :
    gap x.val y.val < r := by
  have he : x.val / r = y.val / r := congrArg Fin.val h
  have hx := Nat.mod_add_div x.val r
  rw [he] at hx
  have hy := Nat.mod_add_div y.val r
  have h₁ := Nat.mod_lt x.val hr
  have h₂ := Nat.mod_lt y.val hr
  unfold gap
  omega

theorem gap_square (x y p : ℕ) :
    (↑(gap x y ^ 2) : ZMod p) = ((x:ZMod p) - (y:ZMod p))^2 := by
  rw [Nat.cast_pow,gap]
  rcases le_total y x with h | h
  · rw [Nat.sub_eq_zero_of_le h,add_zero,Nat.cast_sub h]
  · rw [Nat.sub_eq_zero_of_le h,zero_add,Nat.cast_sub h,sub_sq_comm]

theorem gap_zero {x y : ℕ} (h : gap x y = 0) : x = y := by unfold gap at h; omega

theorem grid_packing {p : ℕ} [Fact p.Prime] (g : Grid) (hu : p.Coprime g.Q)
    (hr : 0 < r) (hsize : 2*(r-1)^2 < p)
    {x y : Grid.Square N} (he : chunk r x.1 = chunk r y.1) (he' : chunk r x.2 = chunk r y.2)
    (hz : Form.norm.zero (reduction g p x - reduction g p y)) : x = y := by
  have hQ : (g.Q:ZMod p) ≠ 0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff]
    exact (Fact.out : p.Prime).coprime_iff_not_dvd.mp hu
  have hd : p ∣ gap x.1.val y.1.val ^ 2 + gap x.2.val y.2.val ^ 2 := by
    rw [← ZMod.natCast_eq_zero_iff,Nat.cast_add,gap_square,gap_square]
    change ((g.m x:ZMod p) - (g.m y:ZMod p))^2 =
      (-1:ZMod p)*((g.n x:ZMod p) - (g.n y:ZMod p))^2 at hz
    apply (mul_left_cancel₀ (pow_ne_zero 2 hQ))
    rw [mul_zero]
    simp only [Grid.m,Grid.n,Nat.cast_add,Nat.cast_mul,Nat.cast_one] at hz
    linear_combination hz
  have ha := Nat.pow_le_pow_left (show gap x.1.val y.1.val ≤ r-1 by
    have := nat_gap hr he; omega) 2
  have hb := Nat.pow_le_pow_left (show gap x.2.val y.2.val ≤ r-1 by
    have := nat_gap hr he'; omega) 2
  have h₀ := Nat.eq_zero_of_dvd_of_lt hd (by omega)
  have h₁ : gap x.1.val y.1.val ^ 2 = 0 := by omega
  have h₂ : gap x.2.val y.2.val ^ 2 = 0 := by omega
  exact Prod.ext (Fin.ext (gap_zero (eq_zero_of_pow_eq_zero h₁)))
    (Fin.ext (gap_zero (eq_zero_of_pow_eq_zero h₂)))

end Pythagorean.Concentration
