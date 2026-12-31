import Pythagorean.CubePartition

/-!
# Uniform oscillation bounds for translates of the smoothing kernel
-/

noncomputable section

namespace Pythagorean.Cube

open Finset
open scoped Classical

variable {M Q N b : ℕ} {R : ℝ} {K : ZMod M → ℂ}

structure Kernel (Q : ℕ) (R : ℝ) (K : ZMod M → ℂ) : Prop where
  bounded : ∀ x, ‖K x‖ ≤ R
  slow : ∀ x, ‖K (x+Q) - K x‖ * M ≤ R

namespace Kernel

theorem walk (h : Kernel Q R K) (x : ZMod M) (a : ℕ) :
    ‖K (x+↑(a*Q : ℕ)) - K x‖ * M ≤ a * R := by
  induction a with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul,Nat.cast_add,← add_assoc,Nat.cast_succ,add_mul,one_mul,add_comm (_*R)]
    refine le_trans (mul_le_mul_of_nonneg_right (norm_sub_le_norm_sub_add_norm_sub _ (K (x+↑(n*Q:ℕ))) _)
      (Nat.cast_nonneg M)) ?_
    rw [add_mul]
    exact add_le_add (h.slow _) ih

theorem oscillation (h : Kernel Q R K) (hQ : 0 < Q) (hr : 0 ≤ R)
    (hb : 0 < b) (hN : N < M) (x : ZMod M) {r : Cells Q b} {n m : ℕ}
    (hn : n ∈ chunk N Q b r) (hm : m ∈ chunk N Q b r) :
    ‖K (x-n) - K (x-m)‖ ≤ R / b := by
  suffices hh : ∀ i ∈ chunk N Q b r, ∀ j ∈ chunk N Q b r, j ≤ i →
      ‖K (x-i) - K (x-j)‖ ≤ R / b by
    rcases le_total m n with h'|h'
    · exact hh n hn m hm h'
    rw [norm_sub_rev]
    exact hh m hm n hn h'
  intro i hi j hj hji
  obtain ⟨a,ha,ha'⟩ := chunk_progression hQ hi hj hji
  have ht := h.walk (x-i) a
  rw [show x-(i:ZMod M)+↑(a*Q:ℕ) = x-j by rw [ha,Nat.cast_add]; abel,norm_sub_rev] at ht
  have hh : (a:ℝ)*b ≤ M := by exact_mod_cast (ha'.trans hN.le)
  have hp : 0 < M := Nat.zero_lt_of_lt hN
  rw [le_div_iff₀ (by positivity : (0:ℝ) < b)]
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < M)
  calc
    _ = ‖K (x-i) - K (x-j)‖ * M * b := by ring
    _ ≤ a*R*b := mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg _)
    _ = R*(a*b) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hh hr

theorem representative (h : Kernel Q R K) (hQ : 0 < Q) (hr : 0 ≤ R)
    (hb : 0 < b) (hN : N < M) (x : ZMod M) (r : Cells Q b) :
    ∃ z : ℂ, ‖z‖ ≤ R ∧ ∀ n ∈ chunk N Q b r, ‖K (x-n) - z‖ ≤ R / b := by
  by_cases hh : (chunk N Q b r).Nonempty
  · obtain ⟨m,hm⟩ := hh
    exact ⟨K (x-m),h.bounded _,fun _ hn => h.oscillation hQ hr hb hN x hn hm⟩
  exact ⟨0,by simpa using hr,fun _ hn => (hh ⟨_,hn⟩).elim⟩

end Kernel

end Pythagorean.Cube

