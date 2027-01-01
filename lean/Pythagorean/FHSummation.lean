import Pythagorean.FHProgressions
import Pythagorean.FHRowGram

/-!
# Summation by parts along one period
-/

noncomputable section

namespace Pythagorean.Cube.FH

open Filter Finset Sieve Concentration
open scoped Topology ComplexConjugate

open Sampling

namespace Fixed

variable {D q : ℕ} {u v : ℕ → ℂ} {A η : ℝ}

def remSum (D q : ℕ) (v : ℕ → ℂ) (i : ℕ) :=
  ∑ n ∈ Icc 1 D, if i ≤ n ∧ (n:ZMod q) = i then v n else 0

theorem rem_zero (q : ℕ) (v : ℕ → ℂ) {i : ℕ} (hi : D < i) : remSum D q v i = 0 := by
  refine sum_eq_zero fun n hn => if_neg ?_
  exact fun h => hi.not_ge (h.1.trans (mem_Icc.mp hn).2)

theorem rem_bound (hc : Cancels D q η v) (he : 0 ≤ η) {i : ℕ} (hi : 0 < i) :
    ‖remSum D q v i‖ ≤ 2*η*D := by
  by_cases h : D < i
  · rw [rem_zero q v h,norm_zero]
    positivity
  let w (x : ZMod q) : ℂ := if x = i then 1 else 0
  have hw (x) : ‖w x‖ ≤ 1 := by unfold w; split <;> simp
  have hl : i-1 ≤ D := by omega
  have ht := prefix_suffix (fun n => v n * w n) hl
  have ha : remSum D q v i =
      (∑ n ∈ Icc 1 D, v n * w n) - ∑ n ∈ Icc 1 (i-1), v n * w n := by
    rw [ht,add_sub_cancel_left]
    refine sum_congr rfl fun n _ => ?_
    by_cases hn : i ≤ n
    · simp [w,hn,show i-1 < n by omega]
    simp [hn,show ¬ i-1 < n by omega]
  rw [ha]
  exact (norm_sub_le _ _).trans ((add_le_add (hc D le_rfl w hw) (hc _ hl w hw)).trans_eq
    (by ring))

theorem rem_step (hq : 0 < q) (v : ℕ → ℂ) {i : ℕ} (hi : i ∈ Icc 1 D) :
    remSum D q v i = v i + remSum D q v (i+q) := by
  have he : v i = ∑ n ∈ Icc 1 D, if i = n then v n else 0 := by
    rw [sum_ite_eq,if_pos hi]
  rw [he,remSum,remSum,← sum_add_distrib]
  refine sum_congr rfl fun n _ => ?_
  by_cases hn : i = n
  · subst n
    simp [show ¬ i+q ≤ i by omega]
  have h : i ≤ n ∧ (n:ZMod q) = i ↔ i+q ≤ n ∧ (n:ZMod q) = (↑(i+q:ℕ):ZMod q) := by
    rw [Nat.cast_add,ZMod.natCast_self,add_zero]
    constructor
    · rintro ⟨hl,hc⟩
      have hd : q ∣ n-i := by rw [← ZMod.natCast_eq_zero_iff,Nat.cast_sub hl,hc,sub_self]
      have := Nat.le_of_dvd (by omega : 0 < n-i) hd
      exact ⟨by omega,hc⟩
    exact fun a => ⟨by omega,a.2⟩
  simp only [if_neg hn,zero_add,h]

theorem partial_summation (D : ℕ) (hq : 0 < q) (v u : ℕ → ℂ) :
    ∑ n ∈ Icc 1 D, v n * u n =
      (∑ n ∈ Icc 1 q, remSum D q v n * u n) +
        ∑ n ∈ Icc 1 D, remSum D q v (n+q) * (u (n+q) - u n) := by
  let F := fun n => remSum D q v n * u n
  have h := (blocks_add F q D).symm.trans ((congrArg
    (fun z => ∑ i ∈ Icc 1 z, F i) (add_comm q D)).trans (blocks_add F D q))
  have hz : ∑ i ∈ Icc 1 q, F (D+i) = 0 := by
    refine sum_eq_zero fun i hi => ?_
    have hp := (mem_Icc.mp hi).1
    rw [show F (D+i) = remSum D q v (D+i) * u (D+i) from rfl,rem_zero _ _ (by omega),zero_mul]
  rw [hz,add_zero] at h
  simp only [F,add_comm q] at h
  simp only [mul_sub]
  rw [sum_sub_distrib,← add_sub_assoc,h,← sum_sub_distrib]
  refine sum_congr rfl fun n hn => ?_
  rw [rem_step hq v hn,add_mul,add_sub_cancel_right]

theorem slow_test (hD : 0 < D) (hq : 0 < q) (_ha : 0 ≤ A) (hu : ∀ n, ‖u n‖ ≤ 2)
    (hs : Slow D q A u) (he : 0 ≤ η) (hc : Cancels D q η v) :
    ‖Sampling.inner D v u‖ ≤ 2*η*(2*q + A) := by
  rw [Sampling.inner,part,norm_div,Complex.norm_natCast,div_le_iff₀ (by positivity : 0 < (D:ℝ)),
    partial_summation D hq v (fun n => conj (u n))]
  refine (norm_add_le _ _).trans (le_trans (add_le_add (norm_sum_le _ _) (norm_sum_le _ _)) ?_)
  have h₁ (n : ℕ) (hn : n ∈ Icc 1 q) :
      ‖remSum D q v n * conj (u n)‖ ≤ 2*η*D*2 := by
    rw [norm_mul,RCLike.norm_conj]
    exact mul_le_mul (rem_bound hc he (mem_Icc.mp hn).1) (hu n) (norm_nonneg _) (by positivity)
  have h₂ (n : ℕ) (hn : n ∈ Icc 1 D) :
      ‖remSum D q v (n+q) * (conj (u (n+q))-conj (u n))‖ ≤ 2*η*A := by
    rw [norm_mul,← map_sub,RCLike.norm_conj]
    refine (mul_le_mul_of_nonneg_right (rem_bound hc he (by omega : 0 < n+q))
      (norm_nonneg _)).trans ?_
    rw [mul_assoc,mul_comm (D:ℝ)]
    exact mul_le_mul_of_nonneg_left (hs n) (by positivity)
  refine (add_le_add (sum_le_sum h₁) (sum_le_sum h₂)).trans_eq ?_
  simp only [sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel]
  ring

end Fixed

end Pythagorean.Cube.FH
