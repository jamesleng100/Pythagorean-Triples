import Pythagorean.SignalLimit

/-!
# Lipschitz continuity of the limiting scalar mean
-/

noncomputable section

namespace Pythagorean.Signal

open Filter Real Finset PrimeScale
open scoped Topology

theorem project_average (X : ℝ) (L : ℂ →L[ℝ] ℝ) (v : ℕ → ℂ) :
    L (average X v) = mean X (fun n => L (v n)) := by
  have hh : average X v = X⁻¹ • (∑ n ∈ interval X, v n) := by
    rw [average,Complex.real_smul,Complex.ofReal_inv,div_eq_mul_inv,mul_comm]
  rw [hh,map_smul,map_sum,smul_eq_mul,mean,div_eq_inv_mul]

namespace Data

variable {ι : Type} (d : Signal.Data ι) {s t : ℝ} (L : ℂ →L[ℝ] ℝ) (hl : ∀ z, |L z| ≤ ‖z‖)

theorem component_limit (t : ℝ) : Tendsto (fun i => mean (d.length t i)
    (fun n => L (d.v i n))) d.P (𝓝 (L (d.value t))) := by
  simpa only [Function.comp_apply,sample,project_average] using
    (L.continuous.tendsto _).comp (d.converges t)

include hl in
theorem compare (hst : s ≤ t) :
    |L (d.value s) - L (d.value t)| ≤ 2*(t-s) := by
  have h (i) (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) :
      exp (s-t) * mean (d.length s i) f ≤ mean (d.length t i) f := by
    have hx : d.length s i ≤ d.length t i :=
      mul_le_mul_of_nonneg_right (exp_le_exp.mpr hst) (d.positive i).le
    have he : exp (s-t) = d.length s i / d.length t i := by
      rw [exp_sub,PrimeScale.Data.length,PrimeScale.Data.length,
        mul_div_mul_right _ _ (d.positive i).ne']
    rw [he]
    exact mean_nested (d.pos s i) hx hf
  have hv (i n) := abs_le.mp ((hl (d.v i n)).trans (d.small i n))
  have hh (r : ℝ) := one_limit.comp (d.large r)
  have h₁ : exp (s-t)*(1+L (d.value s)) ≤ 1+L (d.value t) := by
    apply le_of_tendsto_of_tendsto (((hh s).add (d.component_limit L s)).const_mul _)
      ((hh t).add (d.component_limit L t))
    filter_upwards with i
    simpa only [Function.comp_apply,mean_add] using
      h i (fun n => 1+L (d.v i n)) (fun n => by linarith [(hv i n).1])
  have h₂ : exp (s-t)*(1-L (d.value s)) ≤ 1-L (d.value t) := by
    apply le_of_tendsto_of_tendsto (((hh s).sub (d.component_limit L s)).const_mul _)
      ((hh t).sub (d.component_limit L t))
    filter_upwards with i
    simpa only [Function.comp_apply,mean_sub] using
      h i (fun n => 1-L (d.v i n)) (fun n => sub_nonneg.mpr (hv i n).2)
  have ha := add_one_le_exp (s-t)
  have hu := exp_le_one_iff.mpr (sub_nonpos.mpr hst)
  have hb := abs_le.mp ((hl (d.value s)).trans (d.bound s))
  rw [abs_le]
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.mpr hu) (by linarith : 0 ≤ 1+L (d.value s))]
  nlinarith [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hb.2)]

theorem distance (s t : ℝ) : ‖d.value s - d.value t‖ ≤ 4*|s-t| := by
  have h (A : ℂ →L[ℝ] ℝ) (ha : ∀ z, |A z| ≤ ‖z‖) :
      |A (d.value s - d.value t)| ≤ 2*|s-t| := by
    rw [map_sub]
    rcases le_total s t with h|h
    · rw [abs_sub_comm s t,abs_of_nonneg (sub_nonneg.mpr h)]
      exact d.compare A ha h
    rw [abs_sub_comm (A _),abs_of_nonneg (sub_nonneg.mpr h)]
    exact d.compare A ha h
  exact (Complex.norm_le_abs_re_add_abs_im _).trans
    ((add_le_add (h Complex.reCLM Complex.abs_re_le_norm)
      (h Complex.imCLM Complex.abs_im_le_norm)).trans_eq (by ring))

theorem continuous : Continuous d.value := by
  apply LipschitzWith.continuous (K := 4)
  apply LipschitzWith.of_dist_le_mul
  intro s t
  rw [dist_eq_norm,Real.dist_eq]
  simpa using d.distance s t

end Data

end Pythagorean.Signal

