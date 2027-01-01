import Pythagorean.FHMultiplier
import Pythagorean.FHPrefix

/-!
# Convolution identities with the normalized Haar measure
-/

noncomputable section

namespace Pythagorean.Cube.FH

open Filter Finset Sieve Concentration
open scoped Topology ComplexConjugate

open Fejer

variable {M N Q : ℕ} [Fact M.Prime] {K u : ZMod M → ℂ} {R : ℝ}

def conv (K u : ZMod M → ℂ) (x : ZMod M) := cmean fun t => u t * K (x-t)

theorem conv_cut (hN : N ≤ M) (K : ZMod M → ℂ) (f : ℕ → ℂ) :
    conv K (cut N M f) = smooth N K f := by
  funext x
  exact cut_sum hN f (fun t => K (x-t))

theorem conv_comm (K u : ZMod M → ℂ) : conv K u = conv u K := by
  funext x
  rw [conv,conv,cmean,cmean]
  apply congrArg (· / (Fintype.card (ZMod M):ℂ))
  refine Eq.trans ?_ (Equiv.sum_comp (Equiv.subLeft x) (fun t => K t * u (x-t)))
  refine sum_congr rfl fun t _ => ?_
  change u t * K (x-t) = K (x-t) * u (x-(x-t))
  rw [sub_sub_cancel,mul_comm]

theorem weighted_bound (hK : avg (fun x => ‖K x‖) = 1)
    (hu : ∀ x, ‖u x‖ ≤ R) : ‖cmean (fun x => K x * u x)‖ ≤ R := by
  apply (norm_mean _).trans
  refine le_trans (b := avg fun x => R * ‖K x‖) (avg_mono fun x => ?_) ?_
  · rw [norm_mul,mul_comm]
    exact mul_le_mul_of_nonneg_right (hu x) (norm_nonneg _)
  rw [avg_mul,hK,mul_one]

theorem conv_disk (hK : avg (fun x => ‖K x‖) = 1) (hu : ∀ x, ‖u x‖ ≤ 1)
    (x : ZMod M) : ‖conv K u x‖ ≤ 1 := by
  rw [conv_comm,conv]
  exact weighted_bound hK (fun t => hu (x-t))

theorem conv_pair (K u v : ZMod M → ℂ) :
    cmean (conv K u * v) = cmean fun t => K t * cmean (fun x => u x * v (x+t)) := by
  rw [conv_comm]
  change cmean (fun x => cmean (fun t => K t * u (x-t)) * v x) = _
  simp_rw [← mean_mul_right]
  rw [exchange (fun x t => K t * u (x-t) * v x)]
  apply congrArg cmean
  funext t
  rw [← translate (fun x => K t * u (x-t) * v x) t]
  simp only [add_sub_cancel_right,mul_assoc,Sieve.mean_mul]

theorem conv_fourier (K u : ZMod M → ℂ) (a : ZMod M) :
    Fejer.fourier (conv K u) a = Fejer.fourier K a * Fejer.fourier u a := by
  have h (t : ZMod M) : cmean (fun x => u x * Fejer.wave a (x+t)) = Fejer.wave a t * Fejer.fourier u a := by
    simp only [Fejer.wave_add,← mul_assoc,mean_mul_right,Fejer.fourier]
    rw [mul_comm]
  change cmean (conv K u * Fejer.wave a) = _
  rw [conv_pair]
  simp only [h,← mul_assoc,mean_mul_right]
  rfl

theorem conv_slow (hk : Kernel Q R K) (hu : ∀ x, ‖u x‖ ≤ 1) (x : ZMod M) :
    ‖conv K u (x+Q) - conv K u x‖ * M ≤ R := by
  have hm : 0 < (M:ℝ) := Nat.cast_pos.mpr (Fact.out : M.Prime).pos
  rw [conv,conv,← Sieve.mean_sub,← le_div_iff₀ hm]
  refine Sieve.mean_bound fun t => ?_
  rw [← mul_sub,add_sub_right_comm,norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hu t)).trans
    ((le_div_iff₀ hm).mpr (hk.slow (x-t)))

end Pythagorean.Cube.FH

