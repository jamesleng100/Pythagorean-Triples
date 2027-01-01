import Pythagorean.FHCover
import Pythagorean.FHGowers

/-!
# The dilated Fejér kernel with bandwidth Q V ⌈θ⁻⁴⌉
-/

noncomputable section

namespace Pythagorean.Cube.FH

open Filter Finset Sieve Concentration
open scoped Topology ComplexConjugate

open Fejer

namespace Plan

variable {M : ℕ} [Fact M.Prime] {P : Plan} {θ : ℝ}

/-- The kernel in (3.8) is the kernel of this enlarged plan. -/
def enlarge (P : Plan) {θ : ℝ} (ht : 0 < θ) : Plan :=
  ⟨P.Q,P.L * ⌈1 / θ^4⌉₊,P.period,Nat.mul_pos P.width
    (Nat.ceil_pos.mpr (one_div_pos.mpr (pow_pos ht 4)))⟩

theorem band_enlarge (P : Plan) (ht : 0 < θ) :
    (P.enlarge ht).W = P.W * ⌈1 / θ^4⌉₊ := (mul_assoc _ _ _).symm

theorem error_gain (hm : P.Fits M) (a : ZMod M) :
    ‖1 - Fejer.fourier (P.K M) a‖ ≤ 1 := by
  have hb : P.gain a ≤ 1 :=
    (div_le_one (Nat.cast_pos.mpr P.pos : (0:ℝ) < P.W)).mpr
      (Nat.cast_le.mpr (Nat.sub_le _ _))
  rw [multiplier_eq hm,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hb)]
  exact sub_le_self _ (P.gain_nn _)

theorem near_gain (ht : 0 < θ) (hm : (P.enlarge ht).Fits M) (a : ZMod M)
    (ha : Fejer.length ((P.Q:ZMod M)*a) ≤ P.W) :
    ‖1 - Fejer.fourier ((P.enlarge ht).K M) a‖ ≤ θ^4 := by
  have hp := (P.enlarge ht).pos
  refine (slope ((P.enlarge ht).nz hm) hm hp a).trans ?_
  rw [div_le_iff₀ (Nat.cast_pos.mpr hp)]
  refine (Nat.cast_le.mpr ha).trans ?_
  have ht' : 1 ≤ (⌈1 / θ^4⌉₊:ℝ) * θ^4 :=
    (div_le_iff₀ (pow_pos ht 4)).mp (Nat.le_ceil _)
  rw [band_enlarge,Nat.cast_mul]
  nlinarith only [mul_le_mul_of_nonneg_left ht' (Nat.cast_nonneg P.W)]

theorem fourier_remainder {u : ZMod M → ℂ} (hu : ∀ x, ‖u x‖ ≤ 1)
    (ht : 0 < θ) (hm : (P.enlarge ht).Fits M) (hc : P.Covers θ u)
    (a : ZMod M) :
    ‖Fejer.fourier (u - conv ((P.enlarge ht).K M) u) a‖ ≤
      min (θ^2) ‖Fejer.fourier u a‖ := by
  rw [fourier_sub,conv_fourier,show ∀ z w : ℂ, z - w*z = (1-w)*z from fun z w => by ring,norm_mul]
  have h₁ := mul_le_of_le_one_left (norm_nonneg (Fejer.fourier u a)) (error_gain hm a)
  refine le_min ?_ h₁
  rcases le_total ‖Fejer.fourier u a‖ (θ^2) with h|h
  · exact h₁.trans h
  have hb : ‖Fejer.fourier u a‖ ≤ 1 := by
    refine mean_bound fun x => ?_
    rw [norm_mul,Fejer.wave_norm, mul_one]
    exact hu x
  rcases le_total θ 1 with hl|hl
  · have hp : θ^4 ≤ θ^2 := by
      rw [show θ^4 = θ^2 * θ^2 by ring]
      exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ ht.le hl)
    exact (mul_le_of_le_one_right (norm_nonneg _) hb).trans ((near_gain ht hm a (hc a h)).trans hp)
  exact h₁.trans (hb.trans (one_le_pow₀ hl))

/-- The U² estimate only needs (3.4) and the disk bound.
There is no multiplicativity or inverse assumption here. -/
theorem two_enlarge {u : ZMod M → ℂ} (hu : ∀ x, ‖u x‖ ≤ 1) (ht : 0 < θ)
    (hm : (P.enlarge ht).Fits M) (hc : P.Covers θ u) :
    moment 1 (u - conv ((P.enlarge ht).K M) u) ≤ θ^4 := by
  let v := u - conv ((P.enlarge ht).K M) u
  have h (a : ZMod M) (_ : a ∈ univ) :
      (‖Fejer.fourier v a‖^2)^2 ≤ θ^4 * ‖Fejer.fourier u a‖^2 := by
    obtain ⟨ha,hb⟩ := le_min_iff.mp (fourier_remainder hu ht hm hc a)
    rw [sq (‖Fejer.fourier v a‖^2),show θ^4 = (θ^2)^2 by ring]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) ha 2)
      (pow_le_pow_left₀ (norm_nonneg _) hb 2) (sq_nonneg _) (sq_nonneg _)
  rw [← fourth]
  refine (sum_le_sum h).trans ?_
  rw [← mul_sum,energy]
  exact mul_le_of_le_one_right (by positivity)
    (avg_le fun x => pow_le_one₀ (norm_nonneg _) (hu x))

end Plan

end Pythagorean.Cube.FH
