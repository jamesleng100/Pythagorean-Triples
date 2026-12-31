import Pythagorean.PairFactor
import Pythagorean.StrongAverage

/-!
# The limit agrees with conditional expectation on the fixed sigma algebra
-/

noncomputable section

namespace Pythagorean.Spectrum

open MeasureTheory Filter Set Pythagorean.Spectrum.Unitary
open scoped Topology InnerProductSpace

variable {X ι : Type} [m : MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
  {S : Action μ} {u : ι → Weights} {F : Filter ι} {r : Param → D}
  {v g : Lp ℝ 2 μ}

theorem fixed_measurable (hg : S.koopman.Fixed u F r g) :
    Measurable[factor S u F r, inferInstance] (⇑g) := by
  apply measurable_of_Ioi
  intro a
  let A : Set X := g ⁻¹' Ioi a
  have ha : MeasurableSet A := (Lp.stronglyMeasurable g).measurable measurableSet_Ioi
  refine ⟨ha,Fixed.closed (hg.truncate a)
    (bounded_lp_limit (truncate_apply g a) (event_apply ha) ?_ (indicator_bounds A) ?_)⟩
  · intro n x
    exact ⟨le_min zero_le_one (mul_nonneg (Nat.cast_nonneg _) (le_max_right _ _)),min_le_left _ _⟩
  · intro x
    by_cases hx : a < g x
    · obtain ⟨k,hk⟩ := exists_nat_gt (1 / (g x - a))
      filter_upwards [eventually_ge_atTop k] with n hn
      have hp := sub_pos.mpr hx
      have hh : 1 ≤ (n:ℝ) * (g x - a) :=
        (div_le_iff₀ hp).mp (hk.le.trans (Nat.cast_le.mpr hn))
      rw [max_eq_left hp.le,min_eq_left hh,indicator_of_mem (show x ∈ A from hx)]
    · filter_upwards with n
      rw [max_eq_right (sub_nonpos.mpr (le_of_not_gt hx)),mul_zero,min_eq_right zero_le_one,
        indicator_of_notMem (show x ∉ A from hx)]

theorem conditional_expectation [F.NeBot] (hg : S.koopman.Fixed u F r g)
    (ht : Tendsto (fun i => S.koopman.avg (u i) r v) F (𝓝 g))
    {f : X → ℝ} (hi : Integrable f μ) (hv : ⇑v =ᵐ[μ] f) :
    ⇑g =ᵐ[μ] μ[f | factor S u F r] := by
  refine ae_eq_condExp_of_forall_setIntegral_eq factor_le hi
    (fun _ _ he => integrableOn_Lp_of_measure_ne_top g fact_one_le_two_ennreal.elim he.ne) ?_
    (fixed_measurable hg).stronglyMeasurable.aestronglyMeasurable
  intro A ha _
  obtain ⟨ha,hf⟩ := (show FixedEvent S u F r A from ha)
  have hh := hf.inner ht
  rw [real_inner_comm (event μ ha) g,real_inner_comm (event μ ha) v,event_integral,event_integral] at hh
  exact hh.trans (integral_congr_ae (ae_restrict_of_ae hv))

theorem ScalarLimit.projection [F.NeBot] (h : ScalarLimit u F r) (S : Action μ)
    {f : X → ℝ} (hi : Integrable f μ) (hv : ⇑v =ᵐ[μ] f) :
    Tendsto (fun i => ⟪S.koopman.avg (u i) r v,v⟫_ℝ) F
      (𝓝 (∫ x, (μ[f | factor S u F r] x)^2 ∂μ)) := by
  obtain ⟨g,hg⟩ := S.koopman.strong_limit h v
  have hx := S.koopman.fixed_limit h hg
  have hc := conditional_expectation hx hg hi hv
  have he : ⟪g,v⟫_ℝ = ∫ x, (μ[f | factor S u F r] x)^2 ∂μ := by
    rw [real_inner_comm v g,← hx.inner hg,real_inner_self_eq_norm_sq,sq_integral]
    exact integral_congr_ae <| hc.mono fun x h => congrArg (fun t => t^2) h
  rw [← he]
  exact hg.inner tendsto_const_nhds

end Pythagorean.Spectrum
