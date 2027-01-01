import Pythagorean.CrossRows
import Pythagorean.FibreLaw

/-!
# What two columns reveal about a row

On the fibre of the full parameter, revealing two columns has the
same effect on a row as revealing its two intersection cells. This
continues to hold after one other row is revealed.
-/

noncomputable section

namespace Pythagorean.Components

open Filter MeasureTheory MeasurableSpace Relative Sating Successive

variable {A : System} {P : Ultrafilter Five} {x : Three A.X}

abbrev two (B : System) (k l : Position) := B.slot k ⊔ B.slot l

theorem two_countable (B : System) (k l : Position) :
    @CountablyGenerated (Three B.X) (two B k l) :=
  (CountablyGenerated.comap (k.view (X := B.X))).sup (CountablyGenerated.comap l.view)

theorem two_le (B : System) (P : Ultrafilter Five) (k l : Position) :
    two B k l ≤ Prod.instMeasurableSpace :=
  sup_le (B.slot_le P k) (B.slot_le P l)

namespace Good

variable (h : Good A P x)

theorem row_cells (i k l : Position) :
    Measurable[two h.system k l,two A k l] (row i) := by
  apply Measurable.of_comap_le
  rw [two,two,MeasurableSpace.comap_sup]
  exact sup_le_sup ((h.project i).slot k).comap_le ((h.project i).slot l).comap_le

theorem two_columns (hsat : A.Sated P) (i k l : Position) :
    ∀ᵐ y ∂h.matrixLaw, PreservesLaw (h.matrixFibre y) (fibre A P (row i y))
      (row i) (two h.system k l) (two A k l) := by
  letI := two_countable A k l
  letI := two_countable h.system k l
  let f := h.project i
  exact fibre_law (h.system.Q_le P) (A.Q_le P) (two_le h.system P k l) (two_le A P k l)
    (f.joining P) (f.enlarged P) (h.row_cells i k l) (hsat.law f none)
    (hsat.law f (some (true,k,l)))

abbrev rowField (A : System) (j : Position) :=
  (inferInstance : MeasurableSpace (Three A.X)).comap (row j)

theorem two_columns_and_row (hs : Cube.Structure) (hsat : A.Sated P)
    {i j : Position} (hij : i ≠ j) (k l : Position) :
    ∀ᵐ y ∂h.matrixLaw, PreservesLaw (h.matrixFibre y) (fibre A P (row i y))
      (row i) (rowField A j ⊔ two h.system k l) (two A k l) := by
  letI := two_countable A k l
  letI : @CountablyGenerated (Three (Three A.X)) (rowField A j ⊔ two h.system k l) :=
    (CountablyGenerated.comap (row (X := A.X) j)).sup (two_countable h.system k l)
  let f := h.project i
  have hr : rowField A j ≤ h.reveal j := (measurable_proj _ _ _).comap_le
  have hw : h.system.Q P ⊔ (rowField A j ⊔ two h.system k l) ≤ h.plus j k l := by
    refine sup_le ((base_le _ _ _).trans le_sup_left) ?_
    exact sup_le (hr.trans le_sup_left) le_sup_right
  exact fibre_law (W := rowField A j ⊔ two h.system k l) (h.system.Q_le P) (A.Q_le P)
    (sup_le ((h.project j).joining P).measurable.comap_le (two_le h.system P k l))
    (two_le A P k l) (f.joining P) (f.enlarged P)
    ((h.row_cells i k l).mono le_sup_right le_rfl) (hsat.law f none)
    ((h.row_law_after_pair hs hsat hij k l).restrict_base hw)

end Good
end Pythagorean.Components

