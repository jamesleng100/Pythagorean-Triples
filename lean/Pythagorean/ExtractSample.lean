import Pythagorean.ExtractOrthogonal
import Pythagorean.ExtractSelect

/-!
# Restricting a global L² test to a conditional state
-/

noncomputable section

namespace Pythagorean.Extraction

open MeasureTheory Filter Set Components Cross Lines
open scoped InnerProductSpace InnerProduct ComplexConjugate

variable {X I : Type} {U : MeasurableSpace X} [m : MeasurableSpace X]
  {μ : Measure X} [IsProbabilityMeasure μ] {hu : U ≤ m}

open ProbabilityTheory
open scoped ProbabilityTheory

variable [StandardBorelSpace X]

theorem sample (hu : U ≤ m) (w : Space μ) :
    ∀ᵐ x ∂μ, ∃ u : Space (conditional μ hu x), ⇑u =ᵐ[conditional μ hu x] ⇑w := by
  have hi : Integrable (fun y => ‖w y‖ ^ 2) (conditional μ hu ∘ₘ μ) := by
    rw [stationary]
    exact (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable w)).mp (Lp.memLp w)
  filter_upwards [((Measure.integrable_comp_iff hi.1).mp hi).1] with x hx
  have hw : MemLp (⇑w) 2 (conditional μ hu x) :=
    (memLp_two_iff_integrable_sq_norm (Lp.stronglyMeasurable w).aestronglyMeasurable).mpr hx
  exact ⟨hw.toLp _,hw.coeFn_toLp⟩

theorem Piece.coef_inner (s : Piece μ hu) {x : X} {w : Space μ} {u : Space (conditional μ hu x)}
    (he : ⇑u =ᵐ[conditional μ hu x] ⇑w) : s.coef w x = ⟪s.line x,u⟫_ℂ := by
  rw [coef,line,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [he,circ_apply (μ := conditional μ hu x) s.meas] with y hy hz
  rw [RCLike.inner_apply',hy,hz]
  rfl

theorem multiple_zero {u v w : Space μ} (h : UnitMultiple u v) (hz : ⟪v,w⟫_ℂ = 0) :
    ⟪u,w⟫_ℂ = 0 := by
  obtain ⟨a,ha⟩ := h
  rw [ha,inner_smul_left,hz,mul_zero]

variable [Countable I] {s : I → Piece μ hu} {w : Space μ}

theorem sample_orth (h : Orth s w) :
    ∀ᵐ x ∂μ, ∃ u : Space (conditional μ hu x), ⇑u =ᵐ[conditional μ hu x] ⇑w ∧
      ∀ i, x ∈ (s i).S → ⟪(s i).line x,u⟫_ℂ = 0 := by
  filter_upwards [sample hu w,local_zero h] with x hx hv
  obtain ⟨u,hu'⟩ := hx
  exact ⟨u,hu',fun i hi => ((s i).coef_inner hu').symm.trans (hv i hi)⟩

theorem sample_cover (h : Orth s w) :
    ∀ᵐ x ∂μ, ∃ u : Space (conditional μ hu x), ⇑u =ᵐ[conditional μ hu x] ⇑w ∧
      ∀ v, (∃ i, x ∈ (s i).S ∧ UnitMultiple v ((s i).line x)) → ⟪v,u⟫_ℂ = 0 := by
  filter_upwards [sample_orth h] with x hx
  obtain ⟨u,he,ho⟩ := hx
  refine ⟨u,he,?_⟩
  rintro v ⟨i,hi,hv⟩
  exact multiple_zero hv (ho i hi)

end Pythagorean.Extraction

