import Pythagorean.ReverseFatou

/-!
# Passing a vanishing nonnegative average to components

On each component and for each test separately, zero is a cluster
value for the original filter. This suffices for an approximation
condition required eventually along that filter.
-/

noncomputable section

namespace Pythagorean.Components

open MeasureTheory Filter Set Successive
open scoped Topology

variable {X ι : Type} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
  {F : Filter ι} [F.NeBot] {f : ι → X → ℝ} {C : ℝ}

theorem zero_cluster (hF : Fatou F) (hm : ∀ i, Measurable (f i))
    (hl : ∀ i x, 0 ≤ f i x) (hu : ∀ i x, f i x ≤ C)
    (ht : Tendsto (fun i => ∫ x, f i x ∂μ) F (𝓝 0)) :
    ∀ᵐ x ∂μ, MapClusterPt 0 F (fun i => f i x) := by
  have hb (i x) : |-f i x| ≤ C := by rw [abs_neg,abs_of_nonneg (hl _ _)]; exact hu _ _
  obtain ⟨g,hg,hb',hup,_,h⟩ := hF μ (fun i x => -f i x) C (fun i => (hm i).neg) hb
  have hn (x) : 0 ≤ -g x :=
    neg_nonneg.mpr (hup x 0 (Eventually.of_forall fun i => neg_nonpos.mpr (hl _ _)))
  have hi : Integrable (fun x => -g x) μ := by
    refine (integrable_const C).mono' hg.neg.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs,abs_neg]
    exact hb' x
  have he : (∫ x, -g x ∂μ) = 0 := by
    refine le_antisymm ?_ (integral_nonneg hn)
    rw [integral_neg,neg_nonpos]
    by_contra! hx
    obtain ⟨b,hb₁,hb₂⟩ := exists_between hx
    obtain ⟨i,h₁,h₂⟩ := ((h b hb₁).and (ht.eventually (Iio_mem_nhds (neg_pos.mpr hb₂)))).exists
    rw [integral_neg] at h₁
    change (∫ x, f i x ∂μ) < -b at h₂
    linarith
  have hz := (integral_eq_zero_iff_of_nonneg hn hi).mp he
  filter_upwards [hz] with x hx
  change -g x = 0 at hx
  refine mapClusterPt_iff_frequently.mpr fun s hs => ?_
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp hs
  intro hh
  have ha := hup x (-ε) (hh.mono fun i hi => neg_le_neg (le_of_not_gt fun ht => hi
    (he (by rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg (hl _ _)]; exact ht))))
  linarith

theorem refine_zero (hF : Fatou F) (hm : ∀ i, Measurable (f i))
    (hl : ∀ i x, 0 ≤ f i x) (hu : ∀ i x, f i x ≤ C)
    (ht : Tendsto (fun i => ∫ x, f i x ∂μ) F (𝓝 0)) :
    ∀ᵐ x ∂μ, ∃ P : Ultrafilter ι, (P : Filter ι) ≤ F ∧
      Tendsto (fun i => f i x) (P : Filter ι) (𝓝 0) :=
  (zero_cluster hF hm hl hu ht).mono fun _ h => mapClusterPt_iff_ultrafilter.mp h

end Pythagorean.Components

