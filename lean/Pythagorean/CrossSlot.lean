import Pythagorean.CrossReduce
import Pythagorean.CrossFibre

/-!
# The shared state given a row parameter and a different column

These are statements on the original matrix measure, before fixing
the entire enlarged parameter. Sating for a singleton is used here.
-/

noncomputable section

namespace Pythagorean.Components

open Filter MeasureTheory MeasurableSpace Relative Sating Successive

variable {A : System} {P : Ultrafilter Five} {x : Three A.X}

abbrev rowBase (A : System) (P : Ultrafilter Five) (i : Position) :=
  (A.Q P).comap (row (X := A.X) i)

theorem rowBase_le (A : System) (P : Ultrafilter Five) (i : Position) :
    rowBase A P i ≤ Prod.instMeasurableSpace :=
  (comap_mono (A.Q_le P)).trans (row_meas i).comap_le

theorem cell_meas (A : System) (P : Ultrafilter Five) (i k : Position) :
    Measurable[rowBase A P i,A.U.comap i.view] k.view := by
  apply Measurable.of_comap_le
  rw [comap_comp,show i.view ∘ k.view = k.view ∘ row (X := A.X) i from (funext (cell i k)).symm,
    ← comap_comp]
  exact comap_mono (slot_meas A P k).comap_le

namespace Good

variable (h : Good A P x)

theorem raw_columns (hsat : A.Sated P) (i k l : Position) :
    PreservesLaw h.matrixLaw (A.triple P).law (row i)
      (acrossTwo (Three A.X) k l) (acrossTwo A.X k l) := by
  have hh := hsat.law (h.project i) (some (false,k,l))
  simp only [System.info,Bool.false_eq_true,↓reduceIte,bot_sup] at hh
  exact hh

theorem raw_slot (hsat : A.Sated P) (i k : Position) :
    PreservesLaw h.matrixLaw (A.triple P).law (row i)
      (axis (Three A.X) k) (axis A.X k) := by
  have hh := h.raw_columns hsat i k k
  simp only [acrossTwo,sup_idem] at hh
  exact hh

theorem state_after_other (hs : Cube.Structure) (hp : (P : Filter Five) ≤ five)
    (hsat : A.Sated P) (i : Position) {k l : Position} (hkl : k ≠ l) :
    PreservesLaw h.matrixLaw A.μ (i.view ∘ k.view)
      (joint (rowBase A P i) Prod.instMeasurableSpace l.view) A.U := by
  have hw : axis A.X l ≤ joint (A.Q P) A.m l.view :=
    (measurable_proj _ _ _).comap_le
  have hr : joint (A.Q P) A.m l.view ≤ Prod.instMeasurableSpace :=
    joint_le (A.Q_le P) le_rfl (view_meas _)
  have h₁ := intersection_state (axis_le l) ((h.project i).joining P) (k.marginal (A.triple P))
    hw hr (h.raw_slot hsat i l) ((A.lim P).coordinate_enlarged hp hs A.closed hkl)
  rw [show i.view ∘ k.view = k.view ∘ row (X := A.X) i from (funext (cell i k)).symm]
  refine h₁.restrict_base ?_
  let V := joint (axis (Three A.X) l) (joint (A.Q P) A.m l.view) (row (X := A.X) i)
  have hm : Measurable[V,A.Q P] (row (X := A.X) i) :=
    (measurable_proj _ _ _).mono le_rfl (base_le _ _ _)
  exact joint_le (m := V) hm.comap_le le_rfl (Measurable.of_comap_le (base_le _ _ _))

end Good
end Pythagorean.Components

