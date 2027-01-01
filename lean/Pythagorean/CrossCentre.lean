import Pythagorean.CrossOrder
import Pythagorean.CrossSingle

/-!
# A row and a column are independent given their intersection
-/

noncomputable section

namespace Pythagorean.Components

open Filter MeasureTheory MeasurableSpace Relative Set

variable {X : Type} [m : MeasurableSpace X]
  {μ : Measure (Three (Three X))} {r c : Position → Measure (Three X)}
  {u : Position → Position → Measure X}
  [IsProbabilityMeasure μ] [∀ i, IsProbabilityMeasure (r i)]
  [∀ k, IsProbabilityMeasure (c k)] [∀ i k, IsProbabilityMeasure (u i k)]

abbrev common (X : Type) [MeasurableSpace X] (i k : Position) :=
  (inferInstance : MeasurableSpace X).comap (entry (X := X) i k)

theorem common_row (i k : Position) :
    common X i k = (axis X k).comap (row i) := by
  rw [axis,comap_comp,← entry_row]
  rfl

theorem common_col (i k : Position) :
    common X i k = (axis X i).comap k.view := by
  rw [axis,comap_comp]
  rfl

theorem common_le (i k : Position) : common X i k ≤ Prod.instMeasurableSpace :=
  (entry_meas i k).comap_le

namespace Crossing

variable [StandardBorelSpace X] (s : Crossing μ r c u)
include s

theorem row_given_column (i k : Position) :
    PreservesLaw μ (r i) (row i) (axis (Three X) k) (axis X k) := by
  have h := s.projection i k k
  simp only [acrossTwo,sup_idem] at h
  exact h

theorem column_given_row (i k : Position) :
    PreservesLaw μ (c k) k.view (alongRow X i) (axis X i) :=
  single_reverse (axis_le k) (axis_le i) (s.row_mp i) (s.col_mp k)
    (s.row_given_column i k) ((common_row i k).symm.trans (common_col i k))

theorem independent_at_cell (i k : Position) :
    ∀ᵐ t ∂μ, MeasurePreserving (fun y => (k.view y,row i y))
      (conditional μ (common_le i k) t)
      ((conditional (c k) (axis_le i) (k.view t)).prod
        (conditional (r i) (axis_le k) (row i t))) := by
  have hr : common X i k ≤ alongRow X i := by
    rw [common_row]
    exact comap_mono (axis_le _)
  have hc : common X i k ≤ axis (Three X) k := by
    rw [common_col]
    exact comap_mono (axis_le _)
  have hle : joint (common X i k) Prod.instMeasurableSpace (row i) ≤ alongRow X i :=
    joint_le (m := alongRow X i) hr le_rfl (Measurable.of_comap_le le_rfl)
  exact product_over_base (common_le i k) (axis_le i) (axis_le k)
    (s.col_mp k) (s.row_mp i) (Measurable.of_comap_le (common_col i k).ge)
    (Measurable.of_comap_le (common_row i k).ge)
    ((s.column_given_row i k).restrict_base hle) ((s.row_given_column i k).restrict_base hc)

end Crossing
end Pythagorean.Components

