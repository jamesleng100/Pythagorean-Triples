import Pythagorean.FHMonotone

/-!
# Parseval controls the energy of an increment
-/

noncomputable section

namespace Pythagorean.Cube.FH

open Filter Finset Sieve Concentration
open scoped Topology ComplexConjugate

open Fejer

variable {M : ℕ} [Fact M.Prime]

def power (u : ZMod M → ℂ) := avg (fun x => ‖u x‖^2)

def l1 (u : ZMod M → ℂ) := avg (fun x => ‖u x‖)

theorem gain_inequality {a b : ℝ} (ha : 0 ≤ a) (hb : a ≤ b) (z : ℂ) :
    ‖(b:ℂ)*z - (a:ℂ)*z‖^2 + ‖(a:ℂ)*z‖^2 ≤ ‖(b:ℂ)*z‖^2 := by
  rw [← sub_mul,← Complex.ofReal_sub]
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg ha (sub_nonneg.mpr hb)])
    (sq_nonneg _)

theorem fourier_sub (u v : ZMod M → ℂ) (a : ZMod M) :
    Fejer.fourier (u-v) a = Fejer.fourier u a - Fejer.fourier v a := by
  simp only [Fejer.fourier,Pi.sub_apply,sub_mul,Sieve.mean_sub]

namespace Plan

variable {P P' : Plan}

theorem Refines.increase (h : P.Refines P') (hm : P'.Fits M) (u : ZMod M → ℂ) :
    power (conv (P'.K M) u - conv (P.K M) u) + power (conv (P.K M) u) ≤
      power (conv (P'.K M) u) := by
  simp only [power,← energy,← sum_add_distrib]
  refine sum_le_sum fun a _ => ?_
  rw [fourier_sub,conv_fourier,conv_fourier,multiplier_eq hm,multiplier_eq (h.fits hm)]
  exact gain_inequality (P.gain_nn _) (h.monotone a) _

theorem Refines.error_control (h : P.Refines P') (hm : P'.Fits M)
    {N : ℕ} (hN : N ≤ M) (f : ℕ → ℂ) (ε : ℝ) :
    2*ε * l1 (smooth N (P'.K M) f - smooth N (P.K M) f) + power (smooth N (P.K M) f)
      ≤ ε^2 + power (smooth N (P'.K M) f) := by
  rw [← conv_cut hN,← conv_cut hN]
  have hi := h.increase hm (cut N M f)
  have hl (u : ZMod M → ℂ) : 2*ε*l1 u ≤ ε^2 + power u := by
    have he : (l1 u)^2 ≤ power u := avg_sq (fun x => ‖u x‖)
    linarith [sq_nonneg (ε - l1 u)]
  linarith only [hi,hl (conv (P'.K M) (cut N M f) - conv (P.K M) (cut N M f))]

end Plan

end Pythagorean.Cube.FH

