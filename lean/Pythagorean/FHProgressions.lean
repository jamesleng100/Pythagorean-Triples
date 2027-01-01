import Pythagorean.FHClean

/-!
# Bounded tests on progressions and elementary translation estimates
-/

noncomputable section

namespace Pythagorean.Cube.FH

open Filter Finset Sieve Concentration
open scoped Topology ComplexConjugate

open Sampling

namespace Fixed

variable {N q : ℕ} {v : ℕ → ℂ} {A : ℝ}

def Slow (N q : ℕ) (A : ℝ) (v : ℕ → ℂ) :=
  ∀ n : ℕ, ‖v (n+q) - v n‖ * N ≤ A

def Cancels (N q : ℕ) (η : ℝ) (v : ℕ → ℂ) :=
  ∀ X : ℕ, X ≤ N → ∀ w : ZMod q → ℂ, (∀ x, ‖w x‖ ≤ 1) →
    ‖∑ n ∈ Icc 1 X, v n * w n‖ ≤ η * N

theorem shift_sum (v : ℕ → ℂ) {B : ℝ} (hb : ∀ n, ‖v n‖ ≤ B) (s X : ℕ) :
    ‖(∑ n ∈ Icc 1 X, v (n+s)) - ∑ n ∈ Icc 1 X, v n‖ ≤ 2*s*B := by
  have he := (blocks_add v s X).symm.trans ((congrArg
    (fun z => ∑ i ∈ Icc 1 z, v i) (add_comm s X)).trans (blocks_add v X s))
  have ht : (∑ n ∈ Icc 1 X, v (n+s)) - ∑ n ∈ Icc 1 X, v n =
      (∑ n ∈ Icc 1 s, v (X+n)) - ∑ n ∈ Icc 1 s, v n := by
    simp only [add_comm s] at he
    rw [sub_eq_sub_iff_add_eq_add]
    rw [add_comm _ (∑ n ∈ Icc 1 s, v n),he,add_comm]
  have hu (u : ℕ → ℂ) (h : ∀ n, ‖u n‖ ≤ B) : ‖∑ n ∈ Icc 1 s, u n‖ ≤ s * B :=
    (norm_sum_le _ _).trans ((sum_le_sum (fun n _ => h n)).trans_eq
      (by simp [Nat.card_Icc,nsmul_eq_mul]))
  rw [ht]
  exact (norm_sub_le _ _).trans ((add_le_add (hu _ fun n => hb (X+n)) (hu _ hb)).trans_eq
    (by ring))

theorem difference_many (hs : Slow N q A v) (n k : ℕ) :
    ‖v (n+q*k)-v n‖ * N ≤ k*A := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ,← Nat.add_assoc,Nat.cast_succ,add_mul,one_mul]
    exact (mul_le_mul_of_nonneg_right (norm_sub_le_norm_sub_add_norm_sub _ (v (n+q*k)) _)
      (Nat.cast_nonneg _)).trans (by rw [add_mul]; exact (add_le_add (hs _) ih).trans_eq (add_comm _ _))

theorem step_from_cast {a b k : ℕ} (hq : 0 < q) (hs : Slow N q A v) (ha : 0 ≤ A)
    (hle : a ≤ b) (hu : b ≤ a + q*k) (hc : (a:ZMod q) = b) :
    ‖v b-v a‖ * N ≤ k*A := by
  have hd : q ∣ b-a := by rw [← ZMod.natCast_eq_zero_iff,Nat.cast_sub hle,hc,sub_self]
  obtain ⟨t,ht⟩ := hd
  have hb : b = a+q*t := by omega
  have hl : t ≤ k := Nat.le_of_mul_le_mul_left (by omega : q*t ≤ q*k) hq
  rw [hb]
  exact (difference_many hs _ _).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hl) ha)

theorem sum_blocks (u : ℕ → ℂ) (r X : ℕ) :
    ∑ n ∈ Icc 1 (r*X), u n =
      ∑ t ∈ Icc 1 r, ∑ d ∈ Icc 1 X, u (r*(d-1)+t) := by
  induction X with
  | zero => simp
  | succ X ih =>
    rw [Nat.mul_succ,blocks_add,ih]
    simp only [block_step,Nat.add_sub_cancel,sum_add_distrib]

theorem prefix_suffix {A : Type*} [AddCommMonoid A] (u : ℕ → A) {D i : ℕ} (hi : i ≤ D) :
    ∑ n ∈ Icc 1 D, u n =
      (∑ n ∈ Icc 1 i, u n) + ∑ n ∈ Icc 1 D, if i < n then u n else 0 := by
  have he : (Icc 1 D).filter (fun n => n ≤ i) = Icc 1 i := by
    ext n
    simp only [mem_filter,mem_Icc]
    omega
  rw [← he,sum_filter,← sum_add_distrib]
  refine sum_congr rfl fun n _ => ?_
  rcases le_or_gt n i with h|h
  · simp [h,not_lt.mpr h]
  simp [h,not_le.mpr h]

end Fixed

end Pythagorean.Cube.FH
