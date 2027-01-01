import Pythagorean.CodeJoining
import Pythagorean.CodeSlot
import Pythagorean.CrossSingle

/-!
# The row and a single column meet at a sampled state

An actual square supplies an existential witness. Measurability of
the set of witnesses is not needed for this direction of the argument.
-/

noncomputable section

namespace Pythagorean.Codes

open Components Cross MeasureTheory ProbabilityTheory Filter Sating Successive TopologicalSpace
open scoped ENNReal

variable {A : System} {P : Ultrafilter Five}

def Meet (A : System) (P : Ultrafilter Five) (i k : Position) (y z : Three A.X) : Prop :=
  ∃ (t : Three (Three A.X)) (σ : Measure (Three (Three A.X))), IsProbabilityMeasure σ ∧
    SquareLaws A P σ t ∧ fibre A P y = fibre A P (row i t) ∧
    states A y = states A (row i t) ∧ k.view t = z

variable {x : Three A.X} (h : Good A P x)

theorem row_known (i : Position) :
    ∀ᵐ t ∂h.matrixLaw, ∀ᵐ v ∂conditional h.matrixLaw (rowBase_le A P i) t,
      fibre A P (row i v) = fibre A P (row i t) ∧ states A (row i v) = states A (row i t) := by
  have hr : Measurable[rowBase A P i,A.Q P] (row (X := A.X) i) := Measurable.of_comap_le le_rfl
  have hf : ∀ᵐ t ∂h.matrixLaw, ∀ᵐ v ∂conditional h.matrixLaw (rowBase_le A P i) t,
      fibre A P (row i v) = fibre A P (row i t) :=
    known_law (rowBase_le A P i) (ν := fun t => fibre A P (row i t)) fun _ hs =>
      (mass_meas (μ := (A.triple P).law) (A.Q_le P) (sample_meas hs)).comp hr
  have hs (k : Position) : ∀ᵐ t ∂h.matrixLaw, ∀ᵐ v ∂conditional h.matrixLaw (rowBase_le A P i) t,
      states A (row i v) k = states A (row i t) k :=
    known_law (rowBase_le A P i) (ν := fun t => states A (row i t) k) fun _ hs =>
      ((mass_meas (μ := A.μ) A.closed.1 (sample_meas hs)).comp (slot_meas A P k)).comp hr
  filter_upwards [hf,ae_all_iff.mpr hs] with t ht hu
  filter_upwards [ht,ae_all_iff.mpr hu] with v hv hw
  exact ⟨hv,funext hw⟩

theorem meet_slot (hs : Cube.Structure) (hp : (P : Filter Five) ≤ five) (hc : A.Sated P)
    (he : ∀ᵐ t ∂h.matrixLaw, SquareLaws A P (h.matrixFibre t) t) (i k : Position) :
    ∀ᵐ y ∂(A.triple P).law, ∀ᵐ z ∂slotLaw A.closed.1 (column A P x) i (k.view y),
      Meet A P i k y z := by
  have hr : MeasurePreserving (row i) h.matrixLaw (A.triple P).law := (h.project i).joining P
  refine transfer_ae hr ?_
  filter_upwards [h.single_posterior hs hp hc i k,row_known h i,
    passes (rowBase_le A P i) he] with t ht ht' he'
  rw [cell,slot_at]
  refine transfer_ae ht ?_
  filter_upwards [ht',he'] with v hv hh
  exact ⟨v,h.matrixFibre v,inferInstance,hh,hv.1.symm,hv.2.symm,rfl⟩

theorem in_component (hs : Cube.Structure) (hp : (P : Filter Five) ≤ five) (hc : A.Sated P)
    (i k : Position) :
    ∀ᵐ d ∂(A.triple P).law, ∀ᵐ y ∂(A.triple P).law,
      ∀ᵐ z ∂slotLaw A.closed.1 (column A P d) i (k.view y), Meet A P i k y z := by
  filter_upwards [crossings A hs hp hc] with d hd
  obtain ⟨h,he⟩ := hd
  exact meet_slot h hs hp hc he i k

end Pythagorean.Codes

