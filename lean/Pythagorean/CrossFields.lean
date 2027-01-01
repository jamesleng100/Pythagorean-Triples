import Pythagorean.ComponentJoining
import Pythagorean.SatingKernel

/-!
# Projection identities on the square of a sated system

Use a second extension over the same component to reveal a whole
row without changing the conditional law of a different row.
-/

noncomputable section

namespace Pythagorean.Components

open Filter MeasureTheory MeasurableSpace Joint Sating Relative Successive

variable {X : Type} {U V : MeasurableSpace X}

abbrev row (i : Position) : Three (Three X) → Three X := tripleMap i.view

theorem boxes_mono (hu : U ≤ V) : boxSpace U ≤ boxSpace V := by
  apply generateFrom_mono
  rintro _ ⟨L,M,N,hl,hm,hn,rfl⟩
  exact ⟨L,M,N,hu _ hl,hu _ hm,hu _ hn,rfl⟩

namespace Good

variable {A : System} {P : Ultrafilter Five} {x : Three A.X} (h : Good A P x)

theorem parameter_le (j : Position) : h.system.Q P ≤ (h.withSlot j).Q P := by
  have hle : h.system.U ≤ (h.withSlot j).U :=
    (base_le h.system.U A.m j.view).trans Family.le_over
  exact Family.over_mono (S := (h.system.lim P).action) (w := secondFamily) (boxes_mono hle)

theorem row_revealed (j : Position) :
    Measurable[(h.withSlot j).Q P,Prod.instMeasurableSpace] (row (X := A.X) j) := by
  have hm : Measurable[(h.withSlot j).U,A.m] j.view :=
    (measurable_proj h.system.U A.m j.view).mono Family.le_over le_rfl
  have hk (k : Position) := hm.comp (slot_meas (h.withSlot j) P k)
  exact (hk .first).prodMk ((hk .second).prodMk (hk .third))

abbrev matrixLaw := (h.system.triple P).law
abbrev reveal (j : Position) :=
  joint (h.system.Q P) Prod.instMeasurableSpace (row (X := A.X) j)

theorem reveal_le (j : Position) : h.reveal j ≤ (h.withSlot j).Q P :=
  joint_le (m := (h.withSlot j).Q P) (h.parameter_le j) le_rfl (h.row_revealed j)

theorem row_law (hs : Cube.Structure) (hsat : A.Sated P) {i j : Position} (hij : i ≠ j) :
    PreservesLaw h.matrixLaw (A.triple P).law (row i) (h.reveal j) (A.Q P) :=
  (hsat.law (h.projectWith hs hij) none).restrict_base (h.reveal_le j)

abbrev plus (j k l : Position) := h.reveal j ⊔ (h.system.slot k ⊔ h.system.slot l)

theorem row_law_after_pair (hs : Cube.Structure) (hsat : A.Sated P)
    {i j : Position} (hij : i ≠ j) (k l : Position) :
    PreservesLaw h.matrixLaw (A.triple P).law (row i) (h.plus j k l)
      (A.info P (some (true,k,l))) := by
  have hle : h.plus j k l ≤ (h.withSlot j).info P (some (true,k,l)) := by
    simp only [System.info,if_true]
    exact sup_le_sup (h.reveal_le j) le_rfl
  exact (hsat.law (h.projectWith hs hij) (some (true,k,l))).restrict_base hle

end Good
end Pythagorean.Components

