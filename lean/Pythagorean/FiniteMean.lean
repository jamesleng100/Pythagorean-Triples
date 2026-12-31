import Mathlib

/-!
# Real averages on finite sample spaces
-/

noncomputable section

namespace Pythagorean.Concentration

open Finset
open scoped Classical

variable {I J : Type} [Fintype I]

def avg (f : I → ℝ) : ℝ := (∑ i, f i) / Fintype.card I

theorem avg_const [Nonempty I] (x : ℝ) : avg (fun _ : I => x) = x := by
  have h : (Fintype.card I : ℝ) ≠ 0 := by positivity
  rw [avg,sum_const,card_univ,nsmul_eq_mul,mul_div_cancel_left₀ _ h]

theorem avg_congr {f g : I → ℝ} (h : ∀ i, f i = g i) : avg f = avg g := congrArg avg (funext h)

theorem avg_add (f g : I → ℝ) :
    avg (fun i => f i + g i) = avg f + avg g := by
  rw [avg,avg,avg,sum_add_distrib,add_div]

theorem avg_sub (f g : I → ℝ) :
    avg (fun i => f i - g i) = avg f - avg g := by
  rw [avg,avg,avg,sum_sub_distrib,sub_div]

theorem avg_mul (x : ℝ) (f : I → ℝ) :
    avg (fun i => x * f i) = x * avg f := by
  rw [avg,avg,← mul_sum,mul_div_assoc]

theorem avg_sum (s : Finset J) (f : J → I → ℝ) :
    avg (fun i => ∑ j ∈ s, f j i) = ∑ j ∈ s, avg (f j) := by
  simp only [avg,← Finset.sum_div]
  rw [Finset.sum_comm]

theorem avg_prod [Fintype J] (f : I × J → ℝ) :
    avg f = avg (fun i => avg fun j => f (i,j)) := by
  simp only [avg,Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul,← Finset.sum_div]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem avg_nonneg {f : I → ℝ} (hf : ∀ i, 0 ≤ f i) : 0 ≤ avg f :=
  div_nonneg (sum_nonneg fun i _ => hf i) (Nat.cast_nonneg _)

theorem avg_mono {f g : I → ℝ} (h : ∀ i, f i ≤ g i) : avg f ≤ avg g :=
  div_le_div_of_nonneg_right (sum_le_sum fun i _ => h i) (Nat.cast_nonneg _)

theorem avg_le [Nonempty I] {f : I → ℝ} {c : ℝ} (h : ∀ i, f i ≤ c) : avg f ≤ c :=
  (avg_mono h).trans_eq (avg_const c)

theorem avg_sq [Nonempty I] (f : I → ℝ) : (avg f)^2 ≤ avg (fun i => (f i)^2) := by
  have hh : avg (fun i => 2 * avg f * f i) ≤ avg (fun i => (f i)^2 + (avg f)^2) :=
    avg_mono fun i => by nlinarith [sq_nonneg (f i - avg f)]
  rw [avg_mul,avg_add,avg_const] at hh
  nlinarith

def flag (a : Prop) : ℝ := if a then 1 else 0

theorem flag_bounds (a : Prop) : 0 ≤ flag a ∧ flag a ≤ 1 := by
  unfold flag
  split <;> simp

theorem flag_mul (a b : Prop) : flag a * flag b = flag (a ∧ b) := by
  by_cases ha : a <;> by_cases hb : b <;> simp [flag,ha,hb]

theorem avg_flag (p : I → Prop) :
    avg (fun i => flag (p i)) = ((univ.filter p).card : ℝ) / Fintype.card I := by
  rw [avg]
  simp only [flag,← sum_filter,sum_const,nsmul_eq_mul,mul_one]

end Pythagorean.Concentration
