import Pythagorean.RotationError

/-!
# A Gaussian Kátai criterion on the square

The input functions may change arbitrarily with the side length.
Only correlations between dilations of distinct odd prime norms
are needed, and only the real parts of the correlations enter.
-/

noncomputable section

namespace Pythagorean.Gaussian

open Concentration Filter Finset
open scoped Topology

variable {s : Finset ℕ} (T : Family s) {F : ℕ → Lattice → ℂ}

theorem estimate (hs : ∀ N, Supported N (F N)) (hb : ∀ N z, ‖F N z‖ ≤ 1)
    (hd : Decorrelation F) (T : Family s) :
    ∀ᶠ N in atTop, (mass s)^2 * ‖total N (F N) / (scale N:ℂ)‖^2 ≤ 10*(2*mass s+1) := by
  filter_upwards [rotated_bound T hs hb hd,divisor_error T hb] with N hr he
  have ha : ‖(mass s:ℂ) * total N (F N)‖^2 ≤
      10 * (scale N)^2 * (2*mass s+1) := by
    rw [divisor_identity T (hs N)]
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans ?_
    nlinarith [sq_nonneg (‖∑ z ∈ box N, rotated T (F N) z‖ - ‖errorSum T N (F N)‖)]
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs] at ha
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,div_pow,sq_abs,← mul_div_assoc,
    div_le_iff₀ (pow_pos (scale_pos N) 2)]
  exact ha.trans_eq (by ring)

theorem katai (hs : ∀ N, Supported N (F N)) (hb : ∀ N z, ‖F N z‖ ≤ 1)
    (hd : Decorrelation F) :
    Tendsto (fun N => total N (F N) / (scale N:ℂ)) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨s,T,h⟩ := family_exists (max 1 (30/ε^2))
  have h₁ := (max_lt_iff.mp h).1
  have h₂ := (div_lt_iff₀ (by positivity : 0 < ε^2)).mp (max_lt_iff.mp h).2
  have hp : 0 < mass s := by linarith
  filter_upwards [estimate hs hb hd T] with N hn
  rw [dist_zero_right]
  apply lt_of_pow_lt_pow_left₀ 2 hε.le
  apply lt_of_mul_lt_mul_left _ (sq_nonneg (mass s))
  nlinarith [mul_lt_mul_of_pos_left h₂ hp]

theorem katai_real (hs : ∀ N, Supported N (F N)) (hb : ∀ N z, ‖F N z‖ ≤ 1)
    (hd : Decorrelation F) :
    Tendsto (fun N => (total N (F N)).re / scale N) atTop (𝓝 0) := by
  simpa only [Function.comp_apply,Complex.div_ofReal_re,Complex.zero_re] using
    (Complex.continuous_re.tendsto _).comp (katai hs hb hd)

end Pythagorean.Gaussian

