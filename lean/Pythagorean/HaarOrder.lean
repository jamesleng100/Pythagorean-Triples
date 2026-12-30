import Pythagorean.Ordering

/-!
# Uniform orders from Haar probability on a compact group
-/

noncomputable section

namespace Pythagorean.Ordering

open MeasureTheory TopologicalSpace Set

variable (H : Type*) [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [CompactSpace H] [T2Space H] [MeasurableSpace H] [BorelSpace H]

def whole : PositiveCompacts H :=
  ⟨⟨univ,isCompact_univ⟩,by simp⟩

def uniform : Measure H := Measure.haarMeasure (whole H)

instance : IsProbabilityMeasure (uniform H) where
  measure_univ := Measure.haarMeasure_self (K₀ := whole H)

omit [T2Space H] in
theorem left_preserves (a : H) :
    MeasurePreserving (fun h => a*h) (uniform H) (uniform H) := by
  unfold uniform
  exact measurePreserving_mul_left _ a

end Pythagorean.Ordering

