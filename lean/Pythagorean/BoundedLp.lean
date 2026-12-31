import Pythagorean.Action

/-!
# A bounded convergence lemma for real L² vectors

The sequence may be specified using representatives that agree almost
everywhere with the L² classes. This suffices for both increasing unions
and continuous truncations of a level set.
-/

noncomputable section

namespace Pythagorean.Spectrum

open MeasureTheory Filter Set
open scoped Topology InnerProductSpace

variable {X : Type} [MeasurableSpace X] {μ : Measure X}

theorem sq_integral (v : Lp ℝ 2 μ) : ‖v‖^2 = ∫ x, (v x)^2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  simp only [real_inner_self_eq_norm_sq,Real.norm_eq_abs,sq_abs]

theorem bounded_lp_limit [IsFiniteMeasure μ] {v : ℕ → Lp ℝ 2 μ} {g : Lp ℝ 2 μ}
    {f : ℕ → X → ℝ} {h : X → ℝ} (hv : ∀ n, ⇑(v n) =ᵐ[μ] f n) (hg : ⇑g =ᵐ[μ] h)
    (hf : ∀ n x, f n x ∈ Icc (0:ℝ) 1) (hh : ∀ x, h x ∈ Icc (0:ℝ) 1)
    (ht : ∀ x, ∀ᶠ n in atTop, f n x = h x) : Tendsto v atTop (𝓝 g) := by
  let a (n : ℕ) (x : X) := ((v n - g) x)^2
  have he (n : ℕ) : ∀ᵐ x ∂μ, a n x = (f n x - h x)^2 := by
    filter_upwards [Lp.coeFn_sub (v n) g,hv n,hg] with x hx hv' hg'
    simp only [a,hx,Pi.sub_apply,hv',hg']
  have hm (n) : AEStronglyMeasurable (a n) μ :=
    ((Lp.stronglyMeasurable (v n - g)).measurable.pow_const 2).aestronglyMeasurable
  have hb (n) : ∀ᵐ x ∂μ, ‖a n x‖ ≤ 1 := by
    filter_upwards [he n] with x hx
    rw [hx,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    have h₁ : f n x - h x ≤ 1 := by linarith [(hf n x).2,(hh x).1]
    have h₂ : -1 ≤ f n x - h x := by linarith [(hf n x).1,(hh x).2]
    nlinarith
  have hl : ∀ᵐ x ∂μ, Tendsto (fun n => a n x) atTop (𝓝 0) := by
    filter_upwards [ae_all_iff.mpr he] with x hx
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [ht x] with n hn
    simp [hx,hn]
  have hi := tendsto_integral_of_dominated_convergence (μ := μ) (F := a)
    (f := fun _ => 0) (fun _ => 1) hm (integrable_const _) hb hl
  rw [integral_zero] at hi
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hs : Tendsto (fun n => ‖v n - g‖^2) atTop (𝓝 0) := by
    simp only [sq_integral]
    exact hi
  simpa only [Real.sqrt_zero,Real.sqrt_sq (norm_nonneg _)] using hs.sqrt

end Pythagorean.Spectrum
