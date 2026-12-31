import Mathlib

/-!
# Products of independent complex averages and geometric sums
-/

noncomputable section

namespace Pythagorean.Sieve

open Finset
open scoped Classical

variable {I J : Type} [Fintype I] [Fintype J]

def cmean (f : I → ℂ) := (∑ i, f i) / Fintype.card I

theorem mean_const [Nonempty I] (z : ℂ) : cmean (fun _ : I => z) = z := by
  have h : (Fintype.card I:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [cmean,sum_const,card_univ,nsmul_eq_mul,mul_div_cancel_left₀ _ h]

theorem mean_mul (z : ℂ) (f : I → ℂ) : cmean (fun i => z * f i) = z * cmean f := by
  rw [cmean,cmean,← mul_sum,mul_div_assoc]

theorem mean_sub (f g : I → ℂ) : cmean (fun i => f i - g i) = cmean f - cmean g := by
  rw [cmean,cmean,cmean,sum_sub_distrib,sub_div]

theorem mean_prod (f : I × J → ℂ) :
    cmean f = cmean (fun i => cmean fun j => f (i,j)) := by
  simp only [cmean,Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul,← Finset.sum_div]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem mean_factor [DecidableEq I] {A : I → Type} [∀ i, Fintype (A i)] (f : ∀ i, A i → ℂ) :
    cmean (fun x : ∀ i, A i => ∏ i, f i (x i)) = ∏ i, cmean (f i) := by
  simp only [cmean,← Fintype.prod_sum f,Fintype.card_pi,Nat.cast_prod,prod_div_distrib]

theorem mean_bound [Nonempty I] {f : I → ℂ} {B : ℝ} (h : ∀ i, ‖f i‖ ≤ B) :
    ‖cmean f‖ ≤ B := by
  have hi : (0:ℝ) < Fintype.card I := by positivity
  rw [cmean,norm_div,Complex.norm_natCast,div_le_iff₀ hi,mul_comm B]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun i _ => h i).trans_eq ?_)
  rw [sum_const,card_univ,nsmul_eq_mul]

theorem mean_bound_one [Nonempty I] (f : I → Circle) :
    ‖cmean fun i => (f i:ℂ)‖ ≤ 1 :=
  mean_bound fun _ => (Circle.norm_coe _).le

theorem mean_bound_factor [DecidableEq I] {A : I → Type} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (f : ∀ i, A i → Circle) (j : I) :
    ‖cmean (fun x : ∀ i, A i => ∏ i, (f i (x i):ℂ))‖ ≤
      ‖cmean (fun x => (f j x:ℂ))‖ := by
  rw [mean_factor (A := A) (fun i x => (f i x:ℂ)),norm_prod]
  rw [← mul_prod_erase _ _ (mem_univ j)]
  exact mul_le_of_le_one_right (norm_nonneg _) (prod_le_one (fun _ _ => norm_nonneg _)
    (fun i _ => mean_bound_one (f i)))

theorem mean_geom {n : ℕ} [NeZero n] (z : Circle) (hz : z ≠ 1) (e : ℕ) :
    ‖cmean (fun i : Fin n => ((z ^ (e+i.val) : Circle):ℂ))‖ ≤
      2 / ‖(z:ℂ)-1‖ / n := by
  have hn : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hz' : (0:ℝ) < ‖(z:ℂ)-1‖ := norm_pos_iff.mpr
    (sub_ne_zero.mpr (fun h => hz (Subtype.ext h)))
  simp only [cmean,Circle.coe_pow]
  simp only [pow_add,← mul_sum,norm_div,norm_mul,norm_pow,
    Circle.norm_coe,one_pow,one_mul,Complex.norm_natCast,Fintype.card_fin]
  apply div_le_div_of_nonneg_right _ hn.le
  rw [le_div_iff₀ hz',← norm_mul,Fin.sum_univ_eq_sum_range (fun i => (z:ℂ)^i),
    geom_sum_mul]
  have h := norm_sub_le ((z:ℂ)^n) 1
  rw [norm_one,norm_pow,Circle.norm_coe,one_pow] at h
  linarith

end Pythagorean.Sieve
