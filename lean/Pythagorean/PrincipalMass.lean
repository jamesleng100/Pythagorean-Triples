import Pythagorean.PrincipalTree

/-!
# The finite probability calculus used by the prefix comparison

An unnormalized mass is convenient when restricting both laws to
the same event. Only finite additivity is used.
-/

noncomputable section

namespace Pythagorean.Principal

open Set

structure Mass (X : Type) where
  val : Set X → ℝ
  empty : val ∅ = 0
  nonneg : ∀ A, 0 ≤ val A
  add : ∀ A B, Disjoint A B → val (A ∪ B) = val A + val B

instance {X : Type} : CoeFun (Mass X) fun _ => Set X → ℝ := ⟨Mass.val⟩

namespace Mass

variable {X I : Type} (μ : Mass X) {A B : Set X}

theorem split (A B : Set X) : μ A = μ (A ∩ B) + μ (A \ B) := by
  rw [← μ.add _ _ (disjoint_left.mpr fun _ h h' => h'.2 h.2)]
  congr 1
  ext x
  change x ∈ A ↔ (x ∈ A ∧ x ∈ B) ∨ (x ∈ A ∧ x ∉ B)
  tauto

theorem mono (h : A ⊆ B) : μ A ≤ μ B := by
  rw [μ.split B A,inter_eq_right.mpr h]
  exact le_add_of_nonneg_right (μ.nonneg _)

theorem union_le (A B : Set X) : μ (A ∪ B) ≤ μ A + μ B := by
  have he : A ∪ B = A ∪ (B \ A) := by
    ext x
    change (x ∈ A ∨ x ∈ B) ↔ (x ∈ A ∨ (x ∈ B ∧ x ∉ A))
    tauto
  rw [he,μ.add _ _ (disjoint_left.mpr fun _ h h' => h'.2 h)]
  exact add_le_add le_rfl (μ.mono fun _ hx => hx.1)

theorem cover (s : Finset I) (E : I → Set X) :
    μ (⋃ i ∈ s, E i) ≤ ∑ i ∈ s, μ (E i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [μ.empty]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.set_biUnion_insert]
    exact (μ.union_le _ _).trans (add_le_add le_rfl ih)

theorem union_eq (s : Finset I) (E : I → Set X)
    (hd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (E i) (E j)) :
    μ (⋃ i ∈ s, E i) = ∑ i ∈ s, μ (E i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [μ.empty]
  | @insert i s hi ih =>
    have hdis : Disjoint (E i) (⋃ j ∈ s, E j) := by
      refine disjoint_left.mpr fun x hx hy => ?_
      obtain ⟨j,hj,h⟩ := mem_iUnion₂.mp hy
      exact disjoint_left.mp (hd i (by simp) j (by simp [hj]) (by rintro rfl; contradiction)) hx h
    rw [Finset.sum_insert hi,Finset.set_biUnion_insert,μ.add _ _ hdis,
      ih (fun a ha b hb => hd a (by simp [ha]) b (by simp [hb]))]

theorem disjoint_sum (s : Finset I) (E : I → Set X)
    (hd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (E i) (E j)) :
    ∑ i ∈ s, μ (E i) ≤ μ univ := by
  rw [← μ.union_eq s E hd]
  exact μ.mono (subset_univ _)

def restrict (A : Set X) : Mass X where
  val C := μ (C ∩ A)
  empty := by simp [μ.empty]
  nonneg _ := μ.nonneg _
  add C D hd := by
    rw [union_inter_distrib_right]
    exact μ.add _ _ (hd.mono inter_subset_left inter_subset_left)

end Mass

end Pythagorean.Principal

