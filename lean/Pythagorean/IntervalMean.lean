import Pythagorean.FiniteMean

/-!
# Interval means with the actual real length in the denominator
-/

noncomputable section

namespace Pythagorean.PrimeScale

open Finset Concentration
open scoped BigOperators Classical

def interval (X : ℝ) := Icc 1 ⌊X⌋₊

def mean (X : ℝ) (f : ℕ → ℝ) := (∑ n ∈ interval X, f n)/X

variable {X : ℝ} {f g : ℕ → ℝ}

theorem mean_mono (hx : 0 < X) (h : ∀ n ∈ interval X, f n ≤ g n) :
    mean X f ≤ mean X g := div_le_div_of_nonneg_right (sum_le_sum h) hx.le

theorem mean_add (X : ℝ) (f g : ℕ → ℝ) :
    mean X (fun n => f n + g n) = mean X f + mean X g := by
  rw [mean,mean,mean,sum_add_distrib,add_div]

theorem mean_sub (X : ℝ) (f g : ℕ → ℝ) :
    mean X (fun n => f n - g n) = mean X f - mean X g := by
  rw [mean,mean,mean,sum_sub_distrib,sub_div]

theorem mean_mul (X c : ℝ) (f : ℕ → ℝ) :
    mean X (fun n => c * f n) = c * mean X f := by
  rw [mean,mean,← mul_sum,mul_div_assoc]

theorem mean_sum {J : Type} (X : ℝ) (s : Finset J) (f : J → ℕ → ℝ) :
    mean X (fun n => ∑ j ∈ s, f j n) = ∑ j ∈ s, mean X (f j) := by
  simp only [mean]
  rw [sum_comm (s := interval X),sum_div]

theorem mean_const (X c : ℝ) : mean X (fun _ => c) = ⌊X⌋₊*c/X := by
  simp [mean,interval,Nat.card_Icc,nsmul_eq_mul]

theorem mean_bounds (hx : 0 < X) (h : ∀ n, 0 ≤ f n ∧ f n ≤ 1) :
    mean X f ∈ Set.Icc (0:ℝ) 1 := by
  refine ⟨div_nonneg (sum_nonneg fun n _ => (h n).1) hx.le,?_⟩
  apply (mean_mono (g := fun _ => 1) hx (fun n _ => (h n).2)).trans
  rw [mean_const,mul_one,div_le_one hx]
  exact Nat.floor_le hx.le

theorem mean_multiple (hx : 0 < X) {p : ℕ} (hp : 0 < p) (f : ℕ → ℝ) :
    mean X (fun n => flag (p ∣ n) * f n) =
      (1/(p:ℝ)) * mean (X/p) (fun n => f (p*n)) := by
  have hp' : 0 < (p:ℝ) := by positivity
  have he : (interval X).filter (p ∣ ·) = (interval (X/p)).image (p * ·) := by
    ext m
    simp only [interval,mem_filter,mem_Icc,mem_image]
    constructor
    · rintro ⟨⟨hm,ht⟩,⟨n,rfl⟩⟩⟩
      refine ⟨n,⟨Nat.pos_of_ne_zero (fun hn => by simp [hn] at hm),?_⟩,rfl⟩
      rw [Nat.le_floor_iff (by positivity),le_div_iff₀' hp']
      exact_mod_cast (Nat.le_floor_iff hx.le).mp ht
    rintro ⟨n,⟨hn,ht⟩,rfl⟩
    rw [Nat.le_floor_iff (by positivity),le_div_iff₀' hp'] at ht
    refine ⟨⟨Nat.mul_pos hp hn,?_⟩,dvd_mul_right p n⟩
    rw [Nat.le_floor_iff hx.le]
    exact_mod_cast ht
  have hi : Function.Injective (p * ·) := fun _ _ h => Nat.eq_of_mul_eq_mul_left hp h
  have hh (n : ℕ) : flag (p ∣ n) * f n = if p ∣ n then f n else 0 := by
    by_cases ht : p ∣ n <;> simp [flag,ht]
  simp only [mean,hh,← sum_filter,he,sum_image hi.injOn]
  field_simp

end Pythagorean.PrimeScale

