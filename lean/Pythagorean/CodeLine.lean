import Pythagorean.CodeNormalize

/-!
# Line names and separating neighbourhoods

An open ball of radius one half contains at most one member
of an orthogonal family of normalized names.
-/

noncomputable section

namespace Pythagorean.Codes

open MeasureTheory MeasurableSpace TopologicalSpace Filter Set Function Lines
open scoped Topology ENNReal ComplexConjugate

variable {X : Type} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

open Cross Metric
open scoped InnerProductSpace InnerProduct

variable {μ : Measure X} [IsProbabilityMeasure μ] {h g : X → Circle}

def Valid (μ : Measure X) (c : Name) : Prop :=
  Canonical μ c ∧ Anchor μ (decode c)

def Near (μ : Measure X) (j : ℕ) (c : Name) : Prop := errorSq μ (decode c) j < 1/4

theorem decode_single (c : Name) : Measurable (decode c (X := X)) :=
  compose_two (decode (X := X)) (decode_meas X) (u := fun _ => c) measurable_const measurable_id

abbrev vector (μ : Measure X) [IsProbabilityMeasure μ] (c : Name) : Space μ :=
  circ μ (decode_single c)

theorem Valid.unique {c d : Name} (hc : Valid μ c) (hd : Valid μ d)
    (he : UnitMultiple (vector μ c) (vector μ d)) : c = d :=
  hc.1.unique hd.1 (real_anchor (decode_single c) (decode_single d) hc.2 hd.2 he)

theorem Anchor.congr (ha : Anchor μ h) (he : h =ᵐ[μ] g) : Anchor μ g := by
  have hs : score μ h = score μ g := by
    funext j
    apply integral_congr_ae
    filter_upwards [he] with x hx
    rw [hx]
  unfold Anchor
  rw [← hs]
  exact ha

theorem name_line (μ : Measure X) [IsProbabilityMeasure μ] (hh : Measurable h) :
    ∃ c, Valid μ c ∧ UnitMultiple (vector μ c) (circ μ hh) := by
  obtain ⟨z,hz⟩ := normalize μ hh
  obtain ⟨c,hc,he⟩ := canonical_exists (h := fun x => z * h x) (measurable_const.mul hh) μ
  exact ⟨c,⟨hc,hz.congr he.symm⟩,z,rotated (decode_single c) hh he⟩

theorem ball_exists (μ : Measure X) [IsProbabilityMeasure μ] (c : Name) : ∃ j, Near μ j c := by
  have hd : DenseRange (probe μ) := probes_dense μ (by norm_num)
  obtain ⟨j,hj⟩ := Metric.denseRange_iff.mp hd (vector μ c) (1/2) (by norm_num)
  refine ⟨j,?_⟩
  rw [Near,distance_sq (decode_single c)]
  rw [dist_eq_norm] at hj
  change ‖vector μ c - probe μ j‖ ^ 2 < _
  nlinarith [norm_nonneg (vector μ c - probe μ j)]

theorem eq_in_ball {c d : Name} {j : ℕ} (hc : Valid μ c) (hd : Valid μ d)
    (h₁ : Near μ j c) (h₂ : Near μ j d)
    (ho : UnitMultiple (vector μ c) (vector μ d) ∨ ⟪vector μ c,vector μ d⟫_ℂ = 0) :
    c = d := by
  rcases ho with he|he
  · exact hc.unique hd he
  have hdist : ‖vector μ c - vector μ d‖ ^ 2 = 2 := by
    rw [norm_sub_sq (𝕜 := ℂ),he,map_zero]
    unfold vector
    rw [circ_unit,circ_unit]
    norm_num
  have hsmall (e : Name) (h : Near μ j e) : ‖vector μ e - probe μ j‖ < 1/2 := by
    rw [Near,distance_sq (decode_single e)] at h
    unfold vector
    nlinarith
  have ht := dist_triangle (vector μ c) (probe μ j) (vector μ d)
  rw [dist_comm (probe μ j),dist_eq_norm,dist_eq_norm,dist_eq_norm] at ht
  nlinarith [norm_nonneg (vector μ c - vector μ d),hsmall c h₁,hsmall d h₂]

end Pythagorean.Codes

