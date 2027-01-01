import Pythagorean.ExtractCover
import Pythagorean.ExtractFibre

/-!
# Freezing a middle name and its support when conditioning on the joining
-/

noncomputable section

namespace Pythagorean.Codes

open Components Cross MeasureTheory ProbabilityTheory Filter Sating Successive TopologicalSpace
open scoped ENNReal

variable {A : System} {P : Ultrafilter Five}

open Lines Extraction
open scoped InnerProductSpace InnerProduct ComplexConjugate

variable [Nonempty A.X]

theorem Section.freeze (v : Section A) (s : Piece A.μ A.closed.1) (he : s.φ = v.piece.φ) :
    ∀ᵐ x ∂A.μ, (x ∈ s.S → s.value =ᵐ[state A x] raw (v.name x)) ∧
      (x ∉ s.S → s.value =ᵐ[state A x] (0 : A.X → ℂ)) := by
  filter_upwards [Components.known (μ := A.μ) A.closed.1 v.meas,
    known_event (μ := A.μ) A.closed.1 s.known] with x hx ht
  constructor
  · intro h
    filter_upwards [hx,ht] with y hy hv
    rw [Piece.value,Set.indicator_of_mem (hv.mpr h),he]
    exact congrArg (fun c => raw c y) hy
  intro h
  filter_upwards [ht] with y hy
  exact Set.indicator_of_notMem (mt hy.mp h) _

variable {X : Type} [MeasurableSpace X] {ν : Measure (Three X)} {μ : Measure X}

theorem change_middle (h : MeasurePreserving mid ν μ) (C : Set X) (f : X → ℂ)
    {g g' : X → ℂ} (he : g =ᵐ[μ] g') :
    Extraction.form ν C f g = Extraction.form ν C f g' := by
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae (h.quasiMeasurePreserving.ae he)] with y hy
  rw [hy]

theorem cut_zero (h : MeasurePreserving mid ν μ) (C : Set X) (f : X → ℂ)
    {g : X → ℂ} (he : g =ᵐ[μ] (0 : X → ℂ)) :
    Extraction.form ν C f g = 0 := by
  rw [change_middle h C f he]
  simp [Extraction.form]

end Pythagorean.Codes

