import Pythagorean.FHStrong

/-!
# Fourier gains control both the error energy and its correlation with the input
-/

noncomputable section

namespace Pythagorean.Cube.FH

open Filter Finset Sieve Concentration
open scoped Topology ComplexConjugate

open Sampling

namespace Fixed

variable {M N : ℕ} [Fact M.Prime]

/-- An ordered pair of plans for the two smoothings. -/
structure Stage where
  P : Plan
  T : Plan
  refines : P.Refines T

def Stage.gap (s : Stage) (M N : ℕ) [Fact M.Prime] (f : ℕ → ℂ) :=
  Error N (s.P.K M) (s.T.K M) f

theorem fourier_gain {P : Plan} (hm : P.Fits M) (hn : N ≤ M)
    (f : ℕ → ℂ) (a : ZMod M) :
    Fejer.fourier (smooth N (P.K M) f) a = (P.gain a:ℂ)*Fejer.fourier (cut N M f) a := by
  rw [← conv_cut hn,conv_fourier,Plan.multiplier_eq hm]

theorem gap_gain {s : Stage} (hm : s.T.Fits M) (hn : N ≤ M)
    (f : ℕ → ℂ) (a : ZMod M) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 - s.P.gain a ∧
      Fejer.fourier (s.gap M N f) a = (t:ℂ)*Fejer.fourier (cut N M f) a := by
  have ht : s.T.gain a ≤ 1 :=
    (div_le_one (Nat.cast_pos.mpr s.T.pos : (0:ℝ) < s.T.W)).mpr
      (Nat.cast_le.mpr (Nat.sub_le _ _))
  refine ⟨s.T.gain a - s.P.gain a,sub_nonneg.mpr (s.refines.monotone a),
    sub_le_sub ht le_rfl,?_⟩
  rw [Stage.gap,Error,fourier_sub,fourier_gain hm hn,fourier_gain (s.refines.fits hm) hn,
    Complex.ofReal_sub,sub_mul]

theorem gap_power {s : Stage} (hm : s.T.Fits M) (hn : N ≤ M) (f : ℕ → ℂ) :
    power (cut N M f - s.gap M N f) + power (s.gap M N f) ≤ power (cut N M f) := by
  simp only [power,← Fejer.energy,← sum_add_distrib]
  refine sum_le_sum fun a _ => ?_
  obtain ⟨t,ht,ht',he⟩ := gap_gain hm hn f a
  have hh : t ≤ 1 := ht'.trans (sub_le_self _ (s.P.gain_nn _))
  rw [fourier_sub,he]
  simpa only [Complex.ofReal_one,one_mul] using gain_inequality ht hh (Fejer.fourier (cut N M f) a)

theorem gap_corr {s : Stage} (hm : s.T.Fits M) (hn : N ≤ M) (f : ℕ → ℂ) :
    l1 (s.gap M N f)^2 ≤ ‖part M N (fun n => f n * conj (s.gap M N f n))‖ := by
  let u := cut N M f
  let v := s.gap M N f
  have he (x y : ℂ) : ‖x-y‖^2 = ‖x‖^2 + ‖y‖^2 - 2*(x * conj y).re := by
    simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
      Complex.mul_re,Complex.conj_re,Complex.conj_im]
    ring
  have hc : cmean (fun x => u x * conj (v x)) =
      part M N (fun n => f n * conj (s.gap M N f n)) :=
    cut_sum hn f (fun x => conj (v x))
  rw [← hc]
  refine (avg_sq (fun x => ‖v x‖)).trans (le_trans ?_ (Complex.re_le_norm _))
  have h : power (u-v) + power v ≤ power u := gap_power hm hn f
  simp only [power,Pi.sub_apply,he,avg_sub,avg_add,avg_mul] at h
  rw [re_mean]
  linarith only [h]

theorem gap_two {s : Stage} (hm : s.T.Fits M) (hn : N ≤ M) (f : ℕ → ℂ) :
    moment 1 (s.gap M N f) ≤
      moment 1 (cut N M f - smooth N (s.P.K M) f) := by
  rw [← Fejer.fourth,← Fejer.fourth]
  refine sum_le_sum fun a _ => ?_
  obtain ⟨t,ht,ht',he⟩ := gap_gain hm hn f a
  rw [fourier_sub,fourier_gain (s.refines.fits hm) hn,he,
    show ∀ z : ℂ, z - (s.P.gain a:ℂ)*z = (↑(1-s.P.gain a):ℂ)*z by
      intro z; rw [Complex.ofReal_sub,Complex.ofReal_one]; ring]
  apply pow_le_pow_left₀ (sq_nonneg _)
  apply pow_le_pow_left₀ (norm_nonneg _)
  rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg ht,abs_of_nonneg (ht.trans ht')]
  exact mul_le_mul_of_nonneg_right ht' (norm_nonneg _)

end Fixed

end Pythagorean.Cube.FH
