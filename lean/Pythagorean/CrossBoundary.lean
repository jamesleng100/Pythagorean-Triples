import Pythagorean.CrossCentre
import Pythagorean.FibreLaw

/-!
# Conditioning on one full row and one full column
-/

noncomputable section

namespace Pythagorean.Components

open Filter MeasureTheory MeasurableSpace Relative Set

variable {X : Type} [m : MeasurableSpace X]
  {μ : Measure (Three (Three X))} {r c : Position → Measure (Three X)}
  {u : Position → Position → Measure X}
  [IsProbabilityMeasure μ] [∀ i, IsProbabilityMeasure (r i)]
  [∀ k, IsProbabilityMeasure (c k)] [∀ i k, IsProbabilityMeasure (u i k)]

variable [StandardBorelSpace X]

abbrev boundary (X : Type) [MeasurableSpace X] (i k : Position) :=
  alongRow X i ⊔ axis (Three X) k

theorem boundary_le (i k : Position) : boundary X i k ≤ Prod.instMeasurableSpace :=
  sup_le (row_meas i).comap_le (axis_le k)

abbrev inside (μ : Measure (Three (Three X))) [IsProbabilityMeasure μ] (i k : Position) :=
  conditional μ (boundary_le i k)

theorem sees_row (i k : Position) : Measurable[boundary X i k,Prod.instMeasurableSpace] (row i) :=
  Measurable.of_comap_le le_sup_left

theorem sees_cell (j k : Position) : Measurable[axis (Three X) k,axis X k] (row j) := by
  apply Measurable.of_comap_le
  rw [← common_row,common_col]
  exact comap_mono (axis_le j)

namespace Crossing

variable (s : Crossing μ r c u)
include s

theorem row_on_boundary {i j : Position} (hij : i ≠ j) (k : Position) :
    PreservesLaw μ (r j) (row j) (boundary X i k) (axis X k) := by
  have h := s.extra j i hij.symm k k
  simp only [acrossTwo,sup_idem] at h
  exact h

theorem col_on_boundary (i : Position) {k l : Position} (hkl : k ≠ l) :
    PreservesLaw μ (c l) l.view (boundary X i k) (axis X i) := by
  have h := posterior_one (across_le l k) (across_le l k) (axis_le i) (s.row_mp i)
    (s.projection i l k) (s.cols l k hkl.symm)
    (Measurable.of_comap_le le_sup_left) (Measurable.of_comap_le le_sup_right)
    (cell_comap i l k).le
  exact h.restrict_base (sup_le (base_le _ _ _) (measurable_proj _ _ _).comap_le)

theorem row_inside {i j : Position} (hij : i ≠ j) (k : Position) :
    ∀ᵐ t ∂μ, MeasurePreserving (row j) (inside μ i k t)
      (conditional (r j) (axis_le k) (row j t)) :=
  project_kernel (boundary_le i k) (axis_le k) (s.row_mp j)
    ((sees_cell j k).mono le_sup_right le_rfl) (s.row_on_boundary hij k)

theorem col_inside (i : Position) {k l : Position} (hkl : k ≠ l) :
    ∀ᵐ t ∂μ, MeasurePreserving l.view (inside μ i k t)
      (conditional (c l) (axis_le i) (l.view t)) := by
  have hm : Measurable[boundary X i k,axis X i] l.view := by
    apply Measurable.of_comap_le
    rw [← common_col,common_row]
    exact (MeasurableSpace.comap_mono (axis_le l)).trans (sees_row i k).comap_le
  exact project_kernel (boundary_le i k) (axis_le i) (s.col_mp l) hm (s.col_on_boundary i hkl)

theorem row_and_column {i j : Position} (hij : i ≠ j) (k l : Position) :
    ∀ᵐ t ∂μ, PreservesLaw (inside μ i k t) (conditional (r j) (axis_le k) (row j t))
      (row j) (axis (Three X) l) (axis X l) := by
  letI : @CountablyGenerated (Three X) (axis X l) := CountablyGenerated.comap l.view
  letI : @CountablyGenerated (Three (Three X)) (axis (Three X) l) := CountablyGenerated.comap l.view
  refine fibre_law (boundary_le i k) (axis_le k) (axis_le l) (axis_le l)
    (s.row_mp j) ((sees_cell j k).mono le_sup_right le_rfl) (sees_cell j l)
    (s.row_on_boundary hij k) ?_
  rw [boundary,sup_assoc]
  exact s.extra j i hij.symm k l

end Crossing
end Pythagorean.Components

