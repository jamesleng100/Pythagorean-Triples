import Pythagorean.TailEnvelope

/-!
# Dominated convergence for the iterated order of averaging
-/

noncomputable section

namespace Pythagorean.Successive

open MeasureTheory Filter Set
open scoped Topology

theorem fatou_atTop : Fatou (atTop : Filter ℕ) := by
  intro X _ μ _ f B hm hb
  have he : Measurable (envelope f) :=
    Measurable.iInf (f := tail f) (tail_measurable hm)
  have hbound (x) : |envelope f x| ≤ B := by
    apply abs_le.mpr
    exact ⟨tail_above hb x _ (Eventually.of_forall fun n => (abs_le.mp (hb n x)).1),
      tail_below hb x _ (Eventually.of_forall fun n => (abs_le.mp (hb n x)).2)⟩
  refine ⟨envelope f,he,hbound,tail_below hb,tail_above hb,?_⟩
  have hi {g : X → ℝ} (hg : Measurable g) (hh : ∀ x, |g x| ≤ B) : Integrable g μ := by
    refine (integrable_const B).mono' hg.aestronglyMeasurable ?_
    exact Eventually.of_forall fun x => (Real.norm_eq_abs _).le.trans (hh x)
  have ht : Tendsto (fun n => ∫ x, tail f n x ∂μ) atTop (𝓝 (∫ x, envelope f x ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => B)
      (fun n => (tail_measurable hm n).aestronglyMeasurable)
      (integrable_const _) ?_ (Eventually.of_forall (tail_limit hb))
    exact fun n => Eventually.of_forall fun x =>
      (Real.norm_eq_abs _).le.trans (tail_bound hb n x)
  intro b h
  filter_upwards [ht.eventually (gt_mem_nhds h)] with n hn
  exact lt_of_le_of_lt (integral_mono (hi (hm n) (hb n))
    (hi (tail_measurable hm n) (tail_bound hb n)) (fun x => tail_ge hb x le_rfl)) hn

/-- The coordinates are L, R, K, Y, N in outer-to-inner order. -/
abbrev Five := ℕ × ℕ × ℕ × ℕ × ℕ

def five : Filter Five :=
  atTop.curry (atTop.curry (atTop.curry (atTop.curry atTop)))

theorem fatou_five : Fatou five :=
  fatou_atTop.curry (fatou_atTop.curry (fatou_atTop.curry (fatou_atTop.curry fatou_atTop)))

end Pythagorean.Successive
