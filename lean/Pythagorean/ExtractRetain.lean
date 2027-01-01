import Pythagorean.ExtractSelect
import Pythagorean.ExtractOrthogonal

/-!
# Retain only names with nonzero coefficient against the original test
-/

noncomputable section

namespace Pythagorean.Extraction

open MeasureTheory Filter Set Components Cross Lines
open scoped InnerProductSpace InnerProduct ComplexConjugate

variable {X I : Type} {U : MeasurableSpace X} [m : MeasurableSpace X]
  {μ : Measure X} [IsProbabilityMeasure μ] {hu : U ≤ m}

variable [StandardBorelSpace X] (s : I → Piece μ hu)

def Compatible :=
  ∀ᵐ x ∂μ, ∀ i j, x ∈ (s i).S → x ∈ (s j).S →
    UnitMultiple ((s i).line x) ((s j).line x) ∨ ⟪(s i).line x,(s j).line x⟫_ℂ = 0

variable {s}

theorem discard_orth (hs : Compatible s) (w : Space μ) (j : I)
    (E : Set X) (hE : MeasurableSet[U] E) :
    Orth (fun i => (s i).retain w) (((s j).discard w).cut E hE).vec := by
  intro i B hB
  apply Piece.orthogonal
  filter_upwards [hs] with x hx hi hj
  have hv : (s i).coef w x ≠ 0 := hi.1.2
  have hz : ¬ (s j).coef w x ≠ 0 := hj.1.2
  refine (hx i j hi.1.1 hj.1.1).resolve_left fun he => ?_
  exact hv ((s i).coef_transfer (s j) w he (not_not.mp hz))

theorem select_retained (hs : Compatible s) {a w : Space μ} (hn : ⟪a,w⟫_ℂ ≠ 0)
    (hk : ∀ u : Space μ, Orth s u → ⟪a,u⟫_ℂ = 0) :
    ∃ i E hE, ⟪a,(((s i).retain w).cut E hE).vec⟫_ℂ ≠ 0 := by
  apply select (fun i => (s i).retain w) hn
  rintro _ v rfl hu hv
  apply hk
  intro i E hE
  apply Piece.inner_zero
  have hh : ∀ᵐ x ∂μ, x ∈ ((s i).discard w).S → ((s i).discard w).coef (w-v) x = 0 := by
    apply Piece.coef_ae
    intro B hB
    rw [inner_sub_right,hv _ (discard_orth hs w i B hB),sub_zero]
    apply Piece.inner_zero
    exact Eventually.of_forall fun _ h => not_not.mp h.1.2
  filter_upwards [hh,((s i).retain w).coef_ae (hu i)] with x hx hy ht
  by_cases h : (s i).coef w x ≠ 0
  · exact hy ⟨ht.1,h⟩
  exact hx ⟨ht.1,h⟩

end Pythagorean.Extraction

