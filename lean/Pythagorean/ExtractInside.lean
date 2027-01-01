import Pythagorean.ExtractSelect
import Pythagorean.ExtractOrthogonal

/-!
# Selection in a prescribed countable group of phases
-/

noncomputable section

namespace Pythagorean.Extraction

open MeasureTheory Filter Set Components Cross Lines
open scoped InnerProductSpace InnerProduct ComplexConjugate

variable {X I : Type} {U : MeasurableSpace X} [m : MeasurableSpace X]
  {μ : Measure X} [IsProbabilityMeasure μ] {hu : U ≤ m}

variable [StandardBorelSpace X] [Countable I] (s : I → Piece μ hu)

theorem transfer_zero {w : Space μ} (h : Orth s w) :
    ∀ᵐ x ∂μ, ∀ t : Piece μ hu, (∃ i, x ∈ (s i).S ∧ UnitMultiple (t.line x) ((s i).line x)) →
      t.coef w x = 0 := by
  filter_upwards [local_zero h] with x hx t he
  obtain ⟨i,hi,hv⟩ := he
  exact t.coef_transfer _ _ hv (hx i hi)

theorem select_inside {t : Piece μ hu} {a : Space μ} (hn : ⟪a,t.vec⟫_ℂ ≠ 0)
    (hc : ∀ᵐ x ∂μ, x ∈ t.S → ∃ i, x ∈ (s i).S ∧ UnitMultiple (t.line x) ((s i).line x)) :
    ∃ i E hE, ⟪a,((s i).cut E hE).vec⟫_ℂ ≠ 0 := by
  apply select_full s hn
  intro z hz
  apply t.inner_zero
  filter_upwards [hc,transfer_zero s hz] with x hx he ht
  exact he t (hx ht)

end Pythagorean.Extraction

