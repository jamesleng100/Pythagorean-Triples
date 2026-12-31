import Pythagorean.BaireAngle

/-!
# Bounded real coordinates with finite circle projections
-/

noncomputable section

namespace Pythagorean.Local

open Set Filter Real
open scoped Topology

variable {g : D → ℝ} {C : ℝ}

theorem log_limits (h : ∀ᶠ q in near, |g q| ≤ C)
    (U : Ultrafilter D) (hU : (U : Filter D) ≤ near) :
    ∃ r ∈ Icc (-C) C, Tendsto g U (𝓝 r) := by
  obtain ⟨r,hr,ht⟩ := isCompact_Icc.ultrafilter_le_nhds (U.map g)
    (le_principal_iff.mpr (show ∀ᶠ q in (U : Filter D), g q ∈ Icc (-C) C from
      (h.filter_mono hU).mono fun _ hq => abs_le.mp hq))
  exact ⟨r,hr,ht⟩

theorem finite_logs
    (h : ∀ t : ℝ, {z | MapClusterPt z near (fun q => Circle.exp (t*g q))}.Finite) :
    ∃ B : Set ℝ, B.Finite ∧ ∀ U : Ultrafilter D, (U : Filter D) ≤ near →
      ∃ r ∈ B, Tendsto g U (𝓝 r) := by
  obtain ⟨C,hC⟩ := bounded_from_clusters h
  obtain ⟨q,hq⟩ := hC.exists
  have hc := (abs_nonneg _).trans hq
  let t := 1/(C+1)
  have ht : 0 < t := by unfold t; positivity
  have hh : t*C ≤ 1 := by unfold t; rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]; linarith
  let B := {r | r ∈ Icc (-C) C ∧ MapClusterPt r near g}
  let f := fun r : ℝ => Circle.exp (t*r)
  have hi : InjOn f B := by
    have he := Circle.exp_injOn_Icc (a := -1) (b := 1) (by linarith [Real.pi_gt_three])
    have hm (r) (hr : r ∈ B) : t*r ∈ Icc (-1:ℝ) 1 := by
      rw [mem_Icc,← abs_le,abs_mul,abs_of_pos ht]
      exact (mul_le_mul_of_nonneg_left (abs_le.mpr hr.1) ht.le).trans hh
    exact fun x hx y hy hxy => mul_left_cancel₀ ht.ne' (he (hm x hx) (hm y hy) hxy)
  have hf : Continuous f := Circle.exp.continuous.comp (continuous_const.mul continuous_id)
  have hb : B.Finite := by
    refine ((h t).subset (show f '' B ⊆ _ from ?_)).of_finite_image hi
    rintro _ ⟨r,hr,rfl⟩
    exact hr.2.continuousAt_comp hf.continuousAt
  refine ⟨B,hb,fun U hu => ?_⟩
  obtain ⟨r,hr,ht⟩ := log_limits hC U hu
  exact ⟨r,⟨hr,mapClusterPt_iff_ultrafilter.mpr ⟨U,hu,ht⟩⟩,ht⟩

end Pythagorean.Local

