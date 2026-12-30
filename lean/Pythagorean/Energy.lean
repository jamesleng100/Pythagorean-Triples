import Mathlib

/-!
# The energy estimate at a reference point

All integrals may be taken with respect to the restriction of a probability
measure to a positive-measure event. In particular there is no division by
the probability of that event.
-/

noncomputable section

namespace Pythagorean.Reference

open MeasureTheory Set

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

/-- Integrated form of the tangent-line bound for the square function. -/
theorem second_moment {p : Ω → ℝ} {δ : ℝ} (hd : 0 ≤ δ)
    (hp : Integrable p μ) (h2 : Integrable (fun x => (p x)^2) μ)
    (hm : δ * μ.real univ ≤ ∫ x, p x ∂μ) :
    δ^2 * μ.real univ ≤ ∫ x, (p x)^2 ∂μ := by
  have h := integral_mono ((hp.const_mul (2*δ)).sub (integrable_const (δ^2))) h2
    (show (fun x => 2*δ*p x - δ^2) ≤ (fun x => (p x)^2) from fun x => by
      dsimp
      nlinarith [sq_nonneg (p x - δ)])
  simp only [Pi.sub_apply, integral_sub (hp.const_mul (2*δ)) (integrable_const _),
    integral_const_mul, integral_const, smul_eq_mul] at h
  nlinarith only [h, mul_le_mul_of_nonneg_left hm hd]

/-- The last inequality in the single-reference argument. It needs only
    separate control of the errors in the two slots. -/
theorem projected_bound {p q u v f : Ω → ℝ} {δ ε : ℝ}
    (hd : 0 ≤ δ) (hq : Integrable q μ) (h2 : Integrable (fun x => (q x)^2) μ)
    (hqf : Integrable (fun x => q x * f x) μ)
    (hpf : Integrable (fun x => p x * f x) μ)
    (he : Integrable (fun x => |p x - u x|) μ)
    (he' : Integrable (fun x => |q x - v x|) μ)
    (hf : ∀ᵐ x ∂μ, f x ∈ Icc (0:ℝ) 1)
    (hm : δ * μ.real univ ≤ ∫ x, q x ∂μ)
    (hproj : (∫ x, q x * f x ∂μ) = ∫ x, (q x)^2 ∂μ)
    (hsmall : (∫ x, |p x - u x| ∂μ) ≤ ε * μ.real univ)
    (hsmall' : (∫ x, |q x - v x| ∂μ) ≤ ε * μ.real univ)
    (hclose : ∀ᵐ x ∂μ, |u x - v x| ≤ ε) :
    (δ^2 - 3*ε) * μ.real univ ≤ ∫ x, p x * f x ∂μ := by
  have hlow := second_moment hd hq h2 hm
  rw [← hproj] at hlow
  have h3 : (fun x => q x * f x) ≤ᵐ[μ]
      (fun x => p x * f x + |p x - u x| + |q x - v x| + ε) := by
    filter_upwards [hf, hclose] with x hx hε
    have ht : q x - p x ≤ |p x - u x| + |q x - v x| + ε := by
      linarith [neg_le_abs (p x - u x), le_abs_self (q x - v x), neg_le_abs (u x - v x)]
    rcases le_total (q x) (p x) with h | h
    · have hε' := le_trans (abs_nonneg _) hε
      linarith [mul_le_mul_of_nonneg_right h hx.1, abs_nonneg (p x - u x),
        abs_nonneg (q x - v x)]
    · nlinarith [mul_le_mul_of_nonneg_left hx.2 (sub_nonneg.mpr h)]
  have h := integral_mono_ae hqf (((hpf.add he).add he').add (integrable_const ε)) h3
  simp only [Pi.add_apply, integral_add ((hpf.add he).add he') (integrable_const ε),
    integral_add (hpf.add he) he', integral_add hpf he, integral_const, smul_eq_mul] at h
  linarith

end Pythagorean.Reference

