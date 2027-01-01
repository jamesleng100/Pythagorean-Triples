import Pythagorean.FHGain
import Pythagorean.FHProgressions

/-!
# One normalization for arbitrary prefix and ambient lengths
-/

noncomputable section

namespace Pythagorean.Cube.FH

open Filter Finset Sieve Concentration
open scoped Topology ComplexConjugate

open Sampling

namespace Fixed

variable {M N q : ℕ} {η A : ℝ} {u : ℕ → ℂ}

def ratio (N M : ℕ) := (N:ℂ) / M
def normalize (N M : ℕ) (u : ℕ → ℂ) (n : ℕ) := ratio N M * conj (u n)

theorem ratio_norm (N M : ℕ) : ‖ratio N M‖ = (N:ℝ)/M := by
  rw [ratio,norm_div,Complex.norm_natCast,Complex.norm_natCast]

theorem ratio_le (hm : 0 < M) (hn : N ≤ M) : ‖ratio N M‖ ≤ 1 := by
  rw [ratio_norm,div_le_one (Nat.cast_pos.mpr hm)]
  exact Nat.cast_le.mpr hn

theorem ratio_cancel (hm : 0 < M) (N : ℕ) (c : ℝ) :
    ‖ratio N M‖ * (c*M) = c*N := by
  rw [ratio_norm,div_mul_eq_mul_div,← mul_assoc, mul_div_cancel_right₀ _ (by positivity),mul_comm]

theorem normalize_bounded (hm : 0 < M) (hn : N ≤ M) (hb : ∀ n, ‖u n‖ ≤ 2) (n : ℕ) :
    ‖normalize N M u n‖ ≤ 2 := by
  rw [normalize,norm_mul,RCLike.norm_conj]
  exact (mul_le_of_le_one_left (norm_nonneg _) (ratio_le hm hn)).trans (hb n)

theorem normalize_slow (hm : 0 < M) (hn : N ≤ M) (hs : Slow M q A u) :
    Slow N q A (normalize N M u) := by
  intro n
  rw [normalize,normalize,← mul_sub,← map_sub,norm_mul,RCLike.norm_conj]
  exact (mul_le_mul (mul_le_of_le_one_left (norm_nonneg _) (ratio_le hm hn))
    (Nat.cast_le.mpr hn) (by positivity) (norm_nonneg _)).trans (hs n)

theorem normalize_cancels (hm : 0 < M) (hn : N ≤ M) (h : Cancels M q η u) :
    Cancels N q η (normalize N M u) := by
  intro X hx w hw
  have he : (∑ n ∈ Icc 1 X, normalize N M u n * w (n:ZMod q)) =
      ratio N M * conj (∑ n ∈ Icc 1 X, u n * conj (w (n:ZMod q))) := by
    simp only [normalize,map_sum,map_mul,starRingEnd_self_apply,mul_sum,mul_assoc]
  rw [he,norm_mul,RCLike.norm_conj]
  exact (mul_le_mul_of_nonneg_left (h X (hx.trans hn) (fun a => conj (w a))
    (fun a => by rw [RCLike.norm_conj]; exact hw a)) (norm_nonneg _)).trans_eq
    (ratio_cancel hm _ _)

theorem normalize_corr (hn : 0 < N) (M : ℕ) (f u : ℕ → ℂ) :
    part N N (fun n => f n * normalize N M u n) = part M N (fun n => f n * conj (u n)) := by
  have ht (n : ℕ) : f n * normalize N M u n = ratio N M * (f n * conj (u n)) := by
    unfold normalize
    ring
  simp only [part,ht,← mul_sum,ratio]
  rw [div_mul_eq_mul_div,div_right_comm,mul_div_cancel_left₀ _ (by positivity : (N:ℂ) ≠ 0)]

end Fixed

end Pythagorean.Cube.FH
