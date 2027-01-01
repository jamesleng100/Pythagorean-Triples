import Mathlib

/-!
# A quadratic zero cannot hide a logarithmic singularity

Two divided differences of an analytic function are continuous.
On the right of zero the corresponding differences of x² log x are
x log x and log x, respectively.
-/

noncomputable section

namespace Pythagorean.Drift

open Filter Set Real
open scoped Topology

theorem divided {f : ℝ → ℝ} (h : AnalyticAt ℝ f 0) : AnalyticAt ℝ (dslope f 0) 0 := by
  obtain ⟨p,hp⟩ := h
  exact ⟨_,hp.has_fpower_series_dslope_fslope⟩

theorem drop_factor {f g : ℝ → ℝ} (hf : AnalyticAt ℝ f 0)
    (hg : ContinuousAt g 0) (he : ∀ᶠ x in 𝓝[>] (0:ℝ), f x = x*g x) :
    ∀ᶠ x in 𝓝[>] (0:ℝ), dslope f 0 x = g x := by
  have hh : Tendsto f (𝓝[>] 0) (𝓝 0) := by
    have ht := (continuousAt_id.mul hg).continuousWithinAt (s := Ioi 0)
    simpa only [id_eq,zero_mul] using (show Tendsto (fun x => x*g x) (𝓝[>] 0) (𝓝 (0*g 0))
      from ht).congr' (he.mono fun _ h => h.symm)
  have h₀ : f 0 = 0 := tendsto_nhds_unique hf.continuousAt.continuousWithinAt hh
  filter_upwards [he,self_mem_nhdsWithin] with x hx (hx' : 0 < x)
  rw [dslope_of_ne _ hx'.ne',slope_def_field,h₀,hx,sub_zero,sub_zero,
    mul_div_cancel_left₀ _ hx'.ne']

theorem no_log_square {f : ℝ → ℝ} (hf : AnalyticAt ℝ f 0)
    (he : ∀ᶠ x in 𝓝[>] (0:ℝ), f x = x^2*log x) : False := by
  have hd := divided hf
  have h₁ : ∀ᶠ x in 𝓝[>] (0:ℝ), dslope f 0 x = x*log x :=
    drop_factor hf continuous_mul_log.continuousAt (by simpa only [sq,mul_assoc] using he)
  have hc : ContinuousAt (dslope f 0) 0 := hd.continuousAt
  have h₀ : dslope f 0 0 = 0 := by
    have ht : Tendsto (dslope f 0) (𝓝[>] 0) (𝓝 (0*log 0)) :=
      (show Tendsto (fun x => x*log x) (𝓝[>] 0) (𝓝 (0*log 0)) from
        continuous_mul_log.continuousWithinAt).congr' (h₁.mono fun _ h => h.symm)
    simpa using tendsto_nhds_unique hc.continuousWithinAt ht
  let g := dslope (dslope f 0) 0
  have hg : Tendsto g (𝓝[>] 0) (𝓝 (g 0)) := (divided hd).continuousAt.continuousWithinAt
  obtain ⟨x,hx,hₓ,he',hp⟩ := ((hg.eventually (Ioi_mem_nhds (show g 0 - 1 < g 0 by linarith))).and
    ((tendsto_log_nhdsGT_zero.eventually (eventually_lt_atBot (g 0 - 1))).and
      (h₁.and self_mem_nhdsWithin))).exists
  change 0 < x at hp
  change g 0 - 1 < dslope (dslope f 0) 0 x at hx
  rw [dslope_of_ne _ hp.ne',slope_def_field,he',h₀,sub_zero,sub_zero,
    mul_div_cancel_left₀ _ hp.ne'] at hx
  exact (not_lt.mpr hx.le) hₓ

theorem log_coefficient {f g : ℝ → ℝ} {a : ℝ} (hf : AnalyticAt ℝ f 0)
    (hg : AnalyticAt ℝ g 0) (ha : 0 < a)
    (he : ∀ᶠ x in 𝓝[>] (0:ℝ), f x = g x * (x^2 * log (a*x))) : g 0 = 0 := by
  by_contra h
  apply no_log_square ((hf.div hg h).sub ((analyticAt_id.pow 2).mul
    (analyticAt_const (v := log a))))
  filter_upwards [he, self_mem_nhdsWithin,
    (hg.continuousAt.eventually_ne h).filter_mono nhdsWithin_le_nhds] with x hx (hp : 0 < x) hg'
  simp only [Pi.sub_apply,Pi.div_apply,Pi.mul_apply,id_eq,Pi.pow_apply]
  rw [hx,mul_div_cancel_left₀ _ hg',Real.log_mul ha.ne' hp.ne']
  ring

end Pythagorean.Drift

