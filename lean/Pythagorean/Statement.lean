import Pythagorean.Basic
import Mathlib

/-!
# Equivalent formulations of the target

Palettes can be arbitrary finite types and the domain can be the strictly
positive natural numbers. A successful partition theorem also gives solutions
beyond any prescribed lower bound.
-/

namespace Pythagorean

open Set

theorem PartitionRegular.finite (h : PartitionRegular) {β : Type*} [Finite β]
    (C : ℕ → β) : HasTriple C := by
  let _ := Fintype.ofFinite β
  let e := Fintype.equivFin β
  obtain ⟨x,y,z,ht,ha,hb⟩ := h _ (e ∘ C)
  exact ⟨x,y,z,ht,e.injective ha,e.injective hb⟩

theorem PartitionRegular.finite_range (h : PartitionRegular) {β : Type*}
    (C : ℕ → β) (hr : (range C).Finite) : HasTriple C := by
  let _ := hr.fintype
  obtain ⟨x,y,z,ht,ha,hb⟩ := h.finite (fun n => (⟨C n,mem_range_self n⟩ : range C))
  exact ⟨x,y,z,ht,congrArg Subtype.val ha,congrArg Subtype.val hb⟩

def PositiveForm : Prop :=
  ∀ (β : Type) [Finite β] (C : ℕ+ → β),
    ∃ x y z : ℕ+, (x : ℕ)^2 + (y : ℕ)^2 = (z : ℕ)^2 ∧ C x = C y ∧ C y = C z

theorem partitionRegular_iff_positive : PartitionRegular ↔ PositiveForm := by
  constructor
  · intro h β inst C
    let lift (n : ℕ) : ℕ+ := if hn : 0 < n then ⟨n,hn⟩ else 1
    obtain ⟨x,y,z,⟨hx,hy,hz,he⟩,ha,hb⟩ := h.finite (C ∘ lift)
    refine ⟨⟨x,hx⟩,⟨y,hy⟩,⟨z,hz⟩,he,?_,?_⟩
    · simpa [lift,hx,hy] using ha
    · simpa [lift,hy,hz] using hb
  · intro h r C
    obtain ⟨x,y,z,he,ha,hb⟩ := h (Fin r) (fun n => C n)
    exact ⟨x,y,z,⟨x.pos,y.pos,z.pos,he⟩,ha,hb⟩

theorem PartitionRegular.large (h : PartitionRegular) {β : Type*} [Finite β]
    (C : ℕ → β) (b : ℕ) :
    ∃ x y z, b < x ∧ b < y ∧ b < z ∧ Triple x y z ∧ Same C x y z := by
  obtain ⟨x,y,z,ht,hs⟩ := h.finite (fun n => C ((b+1)*n))
  have hl : ∀ n : ℕ, 0 < n → b < (b+1)*n := by
    intro n hn
    nlinarith
  exact ⟨_,_,_,hl x ht.1,hl y ht.2.1,hl z ht.2.2.1,ht.scale (Nat.succ_pos b),hs⟩

end Pythagorean

