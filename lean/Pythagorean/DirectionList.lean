import Pythagorean.DetectSeparability

/-!
# Common fields of definition after changing the ambient field

Intersect two fields of definition. One lives in A and the other can
live in a larger field still independent from the auxiliary field H.
The coefficient test is used separately at each entry of the tuple.
-/

noncomputable section

namespace Pythagorean.Faces

open Set Filter

variable {E : Type} [Field E] {k A P Q : Subfield E}
    {B H : IntermediateField k E} {p : ℕ} [Fact p.Prime] [CharP E p]

theorem separable_inf (hp : sep P = P) (hq : sep Q = Q) :
    sep (P ⊓ Q) = P ⊓ Q :=
  le_antisymm (le_inf ((sep_mono inf_le_left).trans_eq hp)
    ((sep_mono inf_le_right).trans_eq hq)) (le_sep _)

theorem separable_tests_inf [IsAlgClosed A] [IsAlgClosed H]
    (hd : B.LinearDisjoint H) (ha : A ≤ B.toSubfield)
    (hp : k ≤ P) (hp' : P ≤ A) (hq : k ≤ Q) (hq' : Q ≤ B.toSubfield)
    (h₁ : Pure p P A) (h₂ : Pure p Q B) (h₃ : Pure p (P ⊓ Q) A)
    {T : Set E} (ht : T ⊆ constants (hull A (H : Set E)))
    (hl : T ⊆ sep (hull P (H : Set E))) (hr : T ⊆ sep (hull Q (H : Set E))) :
    T ⊆ sep (hull (P ⊓ Q) (H : Set E)) := by
  intro x hx
  obtain ⟨S,_,_,hs⟩ := detect_separability (H := H) p
    (fun a => hp' (hp a.property)) (ht hx)
  have hq₀ := (hs B hd ha Q (fun a => hq a.property) hq' h₂).mp (hr hx)
  let C := Subfield.extendScalars (hp.trans hp')
  have hc : C.LinearDisjoint H := hd.of_le_left fun _ h => ha h
  have hp₀ := (hs C hc le_rfl P (fun a => hp a.property) hp' h₁).mp (hl hx)
  exact (hs C hc le_rfl (P ⊓ Q) (fun a => ⟨hp a.property,hq a.property⟩)
    (inf_le_left.trans hp') h₃).mpr (fun _ h => ⟨hp₀ h,hq₀ h⟩)

end Pythagorean.Faces

