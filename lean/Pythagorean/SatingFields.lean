import Pythagorean.SatingObject
import Pythagorean.SatingProjection

/-!
# The projection fields used at a crossing

We include the parameter alone, two entire slots with or without
the parameter, and single slots by allowing repeated indices.
-/

noncomputable section

namespace Pythagorean.Sating

open Filter MeasureTheory MeasurableSpace Joint Relative Successive
open scoped InnerProductSpace

open scoped ENNReal

scoped instance twoFinite : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩

instance : Fintype Position where
  elems := {.first,.second,.third}
  complete i := by cases i <;> simp

abbrev FieldIndex := Option (Bool × Position × Position)

variable (A : System) {B : System} (P : Ultrafilter Five)

def System.slot (A : System) (i : Position) := A.m.comap (i.view (X := A.X))

def System.info (A : System) (P : Ultrafilter Five) :
    FieldIndex → MeasurableSpace (Three A.X)
  | none => A.Q P
  | some (b,i,j) => (if b then A.Q P else ⊥) ⊔ (A.slot i ⊔ A.slot j)

theorem System.Q_le : A.Q P ≤ Prod.instMeasurableSpace :=
  (Family.over_closed (box_le A.closed.1) (A.lim P).action secondFamily).1

include P in
theorem System.slot_le (i : Position) : A.slot i ≤ Prod.instMeasurableSpace :=
  (i.marginal (A.triple P)).measurable.comap_le

theorem System.info_le (d : FieldIndex) : A.info P d ≤ Prod.instMeasurableSpace := by
  rcases d with _ | ⟨b,i,j⟩
  · exact A.Q_le P
  refine sup_le ?_ (sup_le (A.slot_le P i) (A.slot_le P j))
  cases b
  · exact bot_le
  · exact A.Q_le P

abbrev System.Space (A : System) (P : Ultrafilter Five) := Lp ℝ 2 (A.triple P).law

def System.projection (d : FieldIndex) : A.Space P →L[ℝ] A.Space P :=
  (lpMeas ℝ ℝ (A.info P d) 2 (A.triple P).law).subtypeL.comp (condExpL2 ℝ ℝ (A.info_le P d))

theorem System.projection_inner (d : FieldIndex) (f g : A.Space P) :
    ⟪A.projection P d f,A.projection P d g⟫_ℝ =
      ⟪f,A.projection P d g⟫_ℝ :=
  project_inner (A.info_le P d) f _ (project_measurable (A.info_le P d) g)

variable {A P}

theorem Factor.slot (f : Factor A B) (i : Position) :
    Measurable[B.slot i,A.slot i] (tripleMap f.π) := by
  apply Measurable.of_comap_le
  rw [System.slot,comap_comp]
  have he : i.view ∘ tripleMap f.π = f.π ∘ i.view := by cases i <;> rfl
  rw [he,← comap_comp]
  exact comap_mono f.mp.measurable.comap_le

theorem Factor.info (f : Factor A B) (P : Ultrafilter Five) (d : FieldIndex) :
    Measurable[B.info P d,A.info P d] (tripleMap f.π) := by
  rcases d with _ | ⟨b,i,j⟩
  · exact f.enlarged P
  apply Measurable.of_comap_le
  simp only [System.info,MeasurableSpace.comap_sup]
  refine sup_le_sup ?_ (sup_le_sup (f.slot i).comap_le (f.slot j).comap_le)
  cases b
  · simp
  exact (f.enlarged P).comap_le

end Pythagorean.Sating

