import Pythagorean.CodeCanonical
import Pythagorean.CrossEvent

/-!
# Testing phase vectors against the countable dense family

The score and squared distance are given by scalar integrals,
so they can later be used with a varying probability measure.
-/

noncomputable section

namespace Pythagorean.Codes

open MeasureTheory MeasurableSpace TopologicalSpace Filter Set Function Lines
open scoped Topology ENNReal ComplexConjugate

variable {X : Type} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

open Cross Metric
open scoped InnerProductSpace InnerProduct

variable {μ : Measure X} [IsProbabilityMeasure μ] {h g : X → Circle}

def probe (μ : Measure X) [IsProbabilityMeasure μ] (j : ℕ) : Space μ :=
  ContinuousMap.toLp 2 μ ℂ (probes X j)

theorem probe_ae (μ : Measure X) [IsProbabilityMeasure μ] (j : ℕ) :
    ⇑(probe μ j) =ᵐ[μ] probes X j :=
  ContinuousMap.coeFn_toLp (𝕜 := ℂ) (p := 2) μ (probes X j)

def score (μ : Measure X) (h : X → Circle) (j : ℕ) :=
  ∫ x, conj (probes X j x) * (h x:ℂ) ∂μ

def errorSq (μ : Measure X) (h : X → Circle) (j : ℕ) : ℝ :=
  ∫ x, ‖(h x:ℂ) - probes X j x‖ ^ 2 ∂μ

theorem raw_circ (hh : Measurable h) (hg : Measurable g) :
    circ μ hh = circ μ hg ↔ h =ᵐ[μ] g := by
  constructor
  · intro he
    have ht := circ_apply (μ := μ) hh
    rw [he] at ht
    filter_upwards [ht,circ_apply (μ := μ) hg] with x hx hy
    exact Subtype.ext (hx.symm.trans hy)
  intro he
  apply Lp.ext
  filter_upwards [circ_apply (μ := μ) hh,circ_apply (μ := μ) hg,he] with x hx hy ht
  rw [hx,hy,ht]

theorem score_inner (hh : Measurable h) (j : ℕ) :
    score μ h j = ⟪probe μ j,circ μ hh⟫_ℂ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [probe_ae μ j,circ_apply (μ := μ) hh] with x hx hy
  rw [RCLike.inner_apply',hx,hy]

theorem norm_sq (v : Space μ) : ‖v‖ ^ 2 = ∫ x, ‖v x‖^2 ∂μ := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ),L2.inner_def]
  change Complex.re (∫ x, ⟪v x,v x⟫_ℂ ∂μ) = _
  refine (integral_re (L2.integrable_inner (𝕜 := ℂ) v v)).symm.trans ?_
  exact integral_congr_ae (Eventually.of_forall fun _ => inner_self_eq_norm_sq (𝕜 := ℂ) _)

theorem distance_sq (hh : Measurable h) (j : ℕ) :
    errorSq μ h j = ‖circ μ hh - probe μ j‖^2 := by
  rw [norm_sq]
  apply integral_congr_ae
  filter_upwards [circ_apply (μ := μ) hh,probe_ae μ j,Lp.coeFn_sub (circ μ hh) (probe μ j)]
    with x hx hy hz
  rw [hz,Pi.sub_apply,hx,hy]

theorem circ_unit (μ : Measure X) [IsProbabilityMeasure μ] (hh : Measurable h) :
    ‖circ μ hh‖^2 = 1 := by
  rw [norm_sq]
  have he : (fun x => ‖circ μ hh x‖ ^ 2) =ᵐ[μ] (fun _ => (1:ℝ)) := by
    filter_upwards [circ_apply (μ := μ) hh] with x hx
    rw [hx,Circle.norm_coe,one_pow]
  rw [integral_congr_ae he,integral_const,probReal_univ,one_smul]

theorem some_score (μ : Measure X) [IsProbabilityMeasure μ] (hh : Measurable h) :
    ∃ j, score μ h j ≠ 0 := by
  by_contra! he
  let V := {v : Space μ | ⟪v,circ μ hh⟫_ℂ = 0}
  have hc : IsClosed V := isClosed_eq (continuous_id.inner continuous_const) continuous_const
  have hr : Set.range (probe μ) ⊆ V := by
    rintro _ ⟨j,rfl⟩
    exact (score_inner hh j).symm.trans (he j)
  have hd : DenseRange (probe μ) := probes_dense μ (by norm_num)
  have hz : circ μ hh = 0 := (inner_self_eq_zero (𝕜 := ℂ)).mp (closure_minimal hr hc (hd (circ μ hh)))
  simpa [hz] using circ_unit μ hh

end Pythagorean.Codes

