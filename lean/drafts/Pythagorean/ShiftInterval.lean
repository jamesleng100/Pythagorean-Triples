import Pythagorean.ShiftTest

/-!
# A backward shift preserving one residue loses only the two ends of an interval
-/

noncomputable section

namespace Pythagorean.Cube

open Sieve Concentration Finset Filter
open scoped Topology ComplexConjugate

namespace Shift

theorem interval {f : ℕ → ℂ} (hb : ∀ n, ‖f n‖ ≤ 1) {a v : ℕ} (hv : a ≤ v) (b : ℕ) :
    ‖∑ n ∈ Ico a v, (f n - f (n-b))‖ ≤ 2*b := by
  let g n := ∑ i ∈ range b, f (n-(i+1))
  have he (n : ℕ) : f n - f (n-b) = g (n+1) - g n := by
    have h := sum_range_succ (fun i => f (n-i)) b
    rw [sum_range_succ'] at h
    simp only [g,Nat.succ_sub_succ_eq_sub,Nat.sub_zero] at h ⊢
    linear_combination h
  have hg (n : ℕ) : ‖g n‖ ≤ b := by
    refine (norm_sum_le _ _).trans ?_
    exact (sum_le_sum fun _ _ => hb _).trans_eq (by simp)
  simp_rw [he]
  rw [sum_Ico_sub _ hv,two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (hg _) (hg _))

def pick (q t : ℕ) (f : ℕ → ℂ) (n : ℕ) := if n % q = t then f n else 0

theorem on_residue {f : ℕ → ℂ} (h₀ : f 0 = 0) {q b : ℕ} (hq : q ∣ b) (t n : ℕ) :
    pick q t f (n-b) = if n%q = t then f (n-b) else 0 := by
  unfold pick
  by_cases hb : b ≤ n
  · have he : n%q = (n-b)%q := by
      conv_lhs => rw [← Nat.sub_add_cancel hb,Nat.add_mod,Nat.mod_eq_zero_of_dvd hq,
        add_zero,Nat.mod_mod]
    rw [he]
  simp [Nat.sub_eq_zero_of_le (le_of_not_ge hb),h₀]

theorem residue_sum (χ : D →* Circle) {q b a v : ℕ} (hq : q ∣ b) (hv : a ≤ v) (t : ℕ) :
    ‖∑ n ∈ Ico a v with n%q = t, (raw χ n - raw χ (n-b))‖ ≤ 2*b := by
  have hb (n) : ‖pick q t (raw χ) n‖ ≤ 1 := by
    unfold pick
    split
    · exact raw_bound _ _
    simp
  have he := interval hb hv b
  simp_rw [on_residue (f := raw χ) (by simp [raw]) hq] at he
  rw [sum_filter]
  refine le_trans (le_of_eq (congrArg norm (Finset.sum_congr rfl ?_))) he
  intro n hn
  by_cases h : n%q = t <;> simp [pick,h]

end Shift
end Pythagorean.Cube

