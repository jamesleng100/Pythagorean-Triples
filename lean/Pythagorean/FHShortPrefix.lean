import Pythagorean.FHSupremum

/-!
# Short prefixes have small error on a large ambient cycle
-/

noncomputable section

namespace Pythagorean.Cube.FH

open Filter Finset Sieve Concentration
open scoped Topology ComplexConjugate

open Sampling

namespace Fixed

variable {s : Stage} {B M N : ℕ} [Fact M.Prime] {f : ℕ → ℂ}

/-- Only the support of the input and the pointwise bound of two for the
increment enter here. This also covers the empty prefix. -/
theorem short_error (hm : s.T.Fits M) (hn : N ≤ M) (hf : Multiplicative f) :
    l1 (s.gap M N f)^2 ≤ (N:ℝ)*2/M := by
  refine (gap_corr hm hn f).trans ?_
  rw [part,norm_div,Complex.norm_natCast]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  refine (norm_sum_le _ _).trans ?_
  have h (n : ℕ) (h : n ∈ Icc 1 N) : ‖f n * conj (s.gap M N f n)‖ ≤ 2 := by
    rw [norm_mul,RCLike.norm_conj]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hf.disk n (mem_Icc.mp h).1)).trans
      (s.gap_bounded hm hn hf _)
  exact (sum_le_sum h).trans_eq (by simp [Nat.card_Icc,nsmul_eq_mul])

/-- Increasing the ambient threshold removes the lower cutoff on the
prefix length, while adding at most η to the pointwise majorant. -/
theorem all_prefixes (B : ℕ) {η : ℝ} (he : 0 < η) :
    ∃ C : ℕ, B ≤ C ∧ ∀ s : Stage, s.size ≤ B →
      ∀ M N : ℕ, ∀ [Fact M.Prime], 2*C ≤ M → N ≤ M → ∀ f, Multiplicative f →
        l1 (s.gap M N f) ≤ maximal s (2*B) f + η := by
  obtain ⟨L,hL⟩ := exists_nat_gt (((2*B:ℕ):ℝ)*2/η^2)
  refine ⟨B+L,Nat.le_add_right _ _,?_⟩
  intro s hs M N hM hm hn f hf
  by_cases hx : 2*B ≤ N
  · exact (majorizes hs hf ⟨M,N,hM.out,hn⟩ hx).trans (le_add_of_nonneg_right he.le)
  have ha : 0 ≤ maximal s (2*B) f := by
    obtain ⟨Y⟩ := long_nonempty (2*B)
    exact (charge_bounds hs hf Y).1.trans (majorizes hs hf Y.val Y.property)
  apply le_add_of_nonneg_of_le ha
  have ht := s.fits (by omega : 2*s.size ≤ M)
  have hu : (N:ℝ)*2/M ≤ η^2 := by
    rw [div_le_iff₀ (Nat.cast_pos.mpr hM.out.pos)]
    have hl : (((2*B:ℕ):ℝ)*2)/η^2 ≤ (M:ℝ) :=
      hL.le.trans (Nat.cast_le.mpr (by omega))
    rw [div_le_iff₀ (by positivity : 0 < η^2),mul_comm (M:ℝ)] at hl
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (not_le.mp hx).le) (by norm_num : (0:ℝ) ≤ 2)).trans hl
  exact le_of_not_gt fun h => ((short_error ht hn hf).trans hu).not_gt
    (pow_lt_pow_left₀ h he.le (by decide : (2:ℕ) ≠ 0))

end Fixed

end Pythagorean.Cube.FH
