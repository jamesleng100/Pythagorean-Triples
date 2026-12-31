import Pythagorean.SpecializeRelation

/-!
# From independence of algebraic matroids to linear disjointness
-/

noncomputable section

namespace Pythagorean.Faces

open Set

variable {k E : Type} [Field k] [Field E] [Algebra k E]

def Directions (A B : IntermediateField k E) :=
  ∀ (n : ℕ) (x : Fin n → E), (∀ i, x i ∈ A) →
    AlgebraicIndependent k x → AlgebraicIndependent B x

variable [IsAlgClosed k] {A B : IntermediateField k E}

theorem Directions.preserve_finite (h : Directions A B) {J : Type} [Fintype J] {b : J → B}
    (hb : LinearIndependent k b) : LinearIndependent A (B.val ∘ b) := by
  apply Fintype.linearIndependent_iff.mpr
  intro g he i
  by_contra hi
  let z := fun j => algebraMap A E (g j / g i)
  have hz : z i = 1 := by rw [show z i = algebraMap A E (g i / g i) from rfl,div_self hi,map_one]
  obtain ⟨n,x,ha,hu,hx⟩ := normal_on_finite z A.toSubalgebra
    (fun j => (g j / g i).property)
  have hs : ∑ j, algebraMap B E (b j) * z j = 0 := by
    rw [← zero_div (algebraMap A E (g i)),← he,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j _
    rw [Algebra.smul_def,Function.comp_apply,show z j = algebraMap A E (g j / g i) from rfl,map_div₀]
    change algebraMap B E (b j) * _ = (algebraMap A E (g j) * algebraMap B E (b j)) / _
    ring
  obtain ⟨c,hc,hs'⟩ := specialize_relation (h n x ha hu) b z i hz hx hs
  have ht : ∑ j, c j • b j = 0 := by
    simpa only [Algebra.smul_def,mul_comm] using hs'
  exact one_ne_zero (hc.symm.trans (Fintype.linearIndependent_iff.mp hb c ht i))

theorem Directions.preserve (h : Directions A B) {J : Type} {b : J → B}
    (hb : LinearIndependent k b) : LinearIndependent A (B.val ∘ b) := by
  apply linearIndependent_iff_finset_linearIndependent.mpr
  intro s
  exact h.preserve_finite (hb.comp (Subtype.val : s → J) Subtype.val_injective)

theorem Directions.disjoint (h : Directions A B) : A.LinearDisjoint B := by
  let b := Module.Free.chooseBasis k B
  exact IntermediateField.LinearDisjoint.of_basis_right b (h.preserve b.linearIndependent)

end Pythagorean.Faces

