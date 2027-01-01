import Pythagorean.CubeAverage

/-!
# A local factor supported on multiples of p has small first moment
-/

noncomputable section

namespace Pythagorean.Residues

open Sieve Concentration Finset Pythagorean.Cube
open scoped Classical

variable {p M : ℕ} [NeZero M]

theorem rare_multiples (hp : 0 < p) (hd : p ∣ M) :
    avg (fun x : ZMod M => flag (p ∣ x.val)) ≤ 1 / (p:ℝ) := by
  let ker (P : ZMod M → Prop) := univ.filter P
  have hmem (P : ZMod M → Prop) {x} (h : x ∈ ker P) : P x := (mem_filter.mp h).2
  let s := ker fun x => p ∣ x.val
  have hs : s.card ≤ M/p := by
    rw [← card_range (M/p)]
    refine card_le_card_of_injOn (fun x : ZMod M => x.val / p) ?_ ?_
    · intro x _
      change x.val / p ∈ range (M / p)
      rw [mem_range,Nat.div_lt_iff_lt_mul hp,Nat.div_mul_cancel hd]
      exact x.val_lt
    intro x hx y hy he
    have hh : x.val / p = y.val / p := he
    have heq := congrArg (p * ·) hh
    rw [Nat.mul_div_cancel' (show p ∣ x.val from hmem _ hx),
      Nat.mul_div_cancel' (show p ∣ y.val from hmem _ hy)] at heq
    exact ZMod.val_injective _ heq
  rw [avg_flag,ZMod.card]
  change (s.card:ℝ) / (M:ℝ) ≤ 1/(p:ℝ)
  rw [div_le_div_iff₀ (Nat.cast_pos.mpr (NeZero.pos M)) (by positivity),one_mul]
  exact_mod_cast (Nat.mul_le_mul_right p hs).trans (Nat.div_mul_le_self M p)

theorem rare_mean (hp : 0 < p) (hd : p ∣ M) {f : ZMod M → ℂ}
    (hf : ∀ a, ‖f a‖ ≤ 1) (he : ∀ a, ¬ p ∣ a.val → f a = 1) :
    avg (fun a => ‖f a - 1‖) ≤ 2 / (p:ℝ) := by
  have hh (x : ZMod M) : ‖f x - 1‖ ≤ 2 * flag (p ∣ x.val) := by
    by_cases hx : p ∣ x.val
    · rw [flag,if_pos hx,mul_one]
      exact (norm_sub_le _ _).trans (by rw [norm_one]; linarith [hf x])
    simp [flag,hx,he x hx]
  refine (avg_mono hh).trans ?_
  rw [avg_mul]
  simpa only [← mul_div_assoc,mul_one] using
    mul_le_mul_of_nonneg_left (rare_multiples hp hd) (by norm_num : (0:ℝ) ≤ 2)

theorem centered_bound {I : Type} [Fintype I] [Nonempty I] (f : I → ℂ) :
    avg (fun x => ‖f x - cmean f‖) ≤ 2 * avg (fun x => ‖f x - 1‖) := by
  have hh := norm_mean (fun x => f x - 1)
  rw [mean_sub,mean_const] at hh
  have he (x : I) : ‖f x - cmean f‖ ≤ ‖f x - 1‖ + ‖cmean f - 1‖ := by
    simpa only [dist_eq_norm] using dist_triangle_right (f x) (cmean f) 1
  refine (avg_mono he).trans ?_
  rw [avg_add,avg_const,two_mul]
  exact add_le_add le_rfl hh

end Pythagorean.Residues

