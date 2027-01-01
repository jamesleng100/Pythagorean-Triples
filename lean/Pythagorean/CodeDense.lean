import Pythagorean.LinePhase

/-!
# A single countable family of tests for every fibre law
-/

noncomputable section

namespace Pythagorean.Codes

open MeasureTheory MeasurableSpace TopologicalSpace Filter Set Function Lines
open scoped Topology ENNReal ComplexConjugate

variable {X : Type} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

def probes (X : Type) [MetricSpace X] [CompactSpace X] : ℕ → C(X,ℂ) := denseSeq C(X,ℂ)

variable {μ : Measure X} [IsProbabilityMeasure μ]

theorem probes_dense (μ : Measure X) [IsProbabilityMeasure μ] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ∞) : DenseRange (fun n => ContinuousMap.toLp p μ ℂ (probes X n)) := by
  have hd := ContinuousMap.toLp_denseRange (E := ℂ) (μ := μ) (𝕜 := ℂ) hp
  exact hd.comp (denseRange_denseSeq C(X,ℂ)) (ContinuousMap.toLp p μ ℂ).continuous

def gap (μ : Measure X) (u v : X → ℂ) : ℝ := ∫ x, ‖u x - v x‖ ∂μ

theorem gap_congr {u v f g : X → ℂ} (hu : u =ᵐ[μ] f) (hv : v =ᵐ[μ] g) :
    gap μ u v = gap μ f g := by
  apply integral_congr_ae
  filter_upwards [hu,hv] with x hx hy
  rw [hx,hy]

theorem probes_approx {u : X → ℂ} (hu : Integrable u μ) {ε : ℝ} (he : 0 < ε) :
    ∃ n, gap μ u (probes X n) < ε := by
  have hm := memLp_one_iff_integrable.mpr hu
  have hd := probes_dense μ (p := 1) (by norm_num)
  obtain ⟨n,hn⟩ := Metric.denseRange_iff.mp hd (hm.toLp u) ε he
  rw [dist_eq_norm,L1.norm_eq_integral_norm] at hn
  refine ⟨n,lt_of_eq_of_lt ?_ hn⟩
  apply integral_congr_ae
  filter_upwards [hm.coeFn_toLp,ContinuousMap.coeFn_toLp (𝕜 := ℂ) (p := 1) μ (probes X n),
    Lp.coeFn_sub (hm.toLp u) (ContinuousMap.toLp 1 μ ℂ (probes X n))] with x hx hy hz
  rw [hz,Pi.sub_apply,hx,hy]

theorem phase_integrable {h : X → Circle} (hh : Measurable h) (μ : Measure X)
    [IsProbabilityMeasure μ] : Integrable (fun x => (h x : ℂ)) μ := by
  refine Integrable.mono' (integrable_const (1:ℝ)) ?_ (Eventually.of_forall fun x => ?_)
  · exact ((show Continuous (fun z : Circle => (z:ℂ)) from
      continuous_subtype_val).measurable.comp hh).aestronglyMeasurable
  exact (Circle.norm_coe (h x)).le

end Pythagorean.Codes

