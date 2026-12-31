import Pythagorean.FinitePowers

/-!
# Choosing a least field inside a finite extension
-/

noncomputable section

namespace Pythagorean.Faces

open Module

variable {E : Type} [Field E] {B L P : Subfield E}

theorem FiniteAbove.below (h : FiniteAbove L B) (hl : L ≤ P) (hp : P ≤ B) :
    FiniteDimensional L (Subfield.extendScalars hl) := by
  obtain ⟨hb,hf⟩ := h
  have he : Subfield.extendScalars hl ≤ Subfield.extendScalars hb := fun _ h => hp h
  exact FiniteDimensional.of_injective (IntermediateField.inclusion he).toLinearMap
    (IntermediateField.inclusion he).injective

theorem FiniteAbove.minimal (h : FiniteAbove L B) (R : Subfield E → Prop)
    (hB : R B) : ∃ P, L ≤ P ∧ P ≤ B ∧ R P ∧ ∀ Q, L ≤ Q → Q ≤ P → R Q → P ≤ Q := by
  classical
  have hb := h.choose
  have he : ∃ n : ℕ, ∃ P : Subfield E, ∃ hl : L ≤ P, P ≤ B ∧ R P ∧
      finrank L (Subfield.extendScalars hl) = n := ⟨_,B,hb,le_rfl,hB,rfl⟩
  obtain ⟨P,hl,hp,hr,hd⟩ := Nat.find_spec he
  refine ⟨P,hl,hp,hr,?_⟩
  intro Q hq h₁ h₂
  have hm : finrank L (Subfield.extendScalars hl) ≤ finrank L (Subfield.extendScalars hq) :=
    hd.le.trans (Nat.find_min' he ⟨Q,hq,h₁.trans hp,h₂,rfl⟩)
  have ht : Subfield.extendScalars hq ≤ Subfield.extendScalars hl := fun _ h => h₁ h
  let := h.below hl hp
  have hh := IntermediateField.eq_of_le_of_finrank_le ht hm
  exact fun _ h => hh.ge h

theorem FiniteAbove.least (h : FiniteAbove L B) (R : Subfield E → Prop) (hB : R B)
    (hi : ∀ P Q, L ≤ P → L ≤ Q → P ≤ B → Q ≤ B → R P → R Q → R (P ⊓ Q)) :
    ∃ P, L ≤ P ∧ P ≤ B ∧ R P ∧ ∀ Q, L ≤ Q → Q ≤ B → R Q → P ≤ Q := by
  obtain ⟨P,hl,hp,hr,hmin⟩ := h.minimal R hB
  refine ⟨P,hl,hp,hr,?_⟩
  intro Q hq h₁ h₂
  exact (hmin _ (le_inf hl hq) inf_le_left (hi P Q hl hq hp h₁ hr h₂)).trans inf_le_right

end Pythagorean.Faces

