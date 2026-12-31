import Pythagorean.SparsePrimes

/-!
# Bounded reciprocal sums and finite unions of exceptional prime sets
-/

noncomputable section

namespace Pythagorean.Concentration

open Finset

variable {A B : Set ℕ}

theorem Sparse.of_bound {M : ℝ} (hb : ∀ s : Finset ℕ, (∀ p ∈ s, Nat.Prime p ∧ p ∈ A) →
    ∑ p ∈ s, 1/(p:ℝ) ≤ M) : Sparse A := by
  by_contra hn
  unfold Sparse at hn
  push Not at hn
  obtain ⟨δ,hδ,h⟩ := hn
  have aux (n : ℕ) : ∃ s : Finset ℕ, (∀ p ∈ s, Nat.Prime p ∧ p ∈ A) ∧
      (n:ℝ)*δ ≤ ∑ p ∈ s, 1/(p:ℝ) := by
    induction n with
    | zero => exact ⟨∅,by simp,by simp⟩
    | succ n ih =>
      obtain ⟨s,hs,hh⟩ := ih
      obtain ⟨t,ht,h'⟩ := h (s.sup id)
      have hj : Disjoint s t := disjoint_left.mpr fun p hp hp' =>
        not_le.mpr (ht p hp').2.2 (le_sup (f := id) hp)
      refine ⟨s ∪ t,?_,?_⟩
      · intro p hp
        rcases mem_union.mp hp with h₁|h₂
        · exact hs p h₁
        exact ⟨(ht p h₂).1,(ht p h₂).2.1⟩
      · rw [sum_union hj,Nat.cast_succ,add_mul,one_mul]
        exact add_le_add hh h'
  obtain ⟨n,hn⟩ := exists_nat_gt (M/δ)
  obtain ⟨s,hs,hh⟩ := aux n
  exact ((div_lt_iff₀ hδ).mp hn).not_ge (hh.trans (hb s hs))

theorem Sparse.mono (h : Sparse A) (hs : B ⊆ A) : Sparse B := by
  intro ε he
  obtain ⟨k,hk⟩ := h ε he
  exact ⟨k,fun s ht => hk s fun p hp =>
    ⟨(ht p hp).1,hs (ht p hp).2.1,(ht p hp).2.2⟩⟩

theorem Sparse.union (h : Sparse A) (h' : Sparse B) : Sparse (A ∪ B) := by
  classical
  intro ε he
  obtain ⟨k,hk⟩ := h (ε/2) (half_pos he)
  obtain ⟨l,hl⟩ := h' (ε/2) (half_pos he)
  refine ⟨max k l,fun s hs => ?_⟩
  rw [← sum_filter_add_sum_filter_not s (· ∈ A)]
  apply lt_of_lt_of_eq _ (add_halves ε)
  apply add_lt_add
  · apply hk
    intro p hp
    obtain ⟨ha,hb⟩ := mem_filter.mp hp
    exact ⟨(hs p ha).1,hb,(le_max_left k l).trans_lt (hs p ha).2.2⟩
  apply hl
  intro p hp
  obtain ⟨ha,hb⟩ := mem_filter.mp hp
  exact ⟨(hs p ha).1,(hs p ha).2.1.resolve_left hb,(le_max_right k l).trans_lt (hs p ha).2.2⟩

theorem Sparse.biUnion {ι : Type} {s : Finset ι} {E : ι → Set ℕ}
    (h : ∀ i ∈ s, Sparse (E i)) : Sparse (⋃ i ∈ s, E i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [show (⋃ i ∈ (∅ : Finset ι), E i) = ∅ by simp]
    exact Sparse.of_bound (M := 0) fun t ht => by
      have : t = ∅ := eq_empty_iff_forall_notMem.mpr fun p hp => (ht p hp).2
      simp [this]
  | @insert i s hi ih =>
    rw [Finset.set_biUnion_insert]
    exact (h _ (Finset.mem_insert_self _ _)).union
      (ih fun j hj => h _ (Finset.mem_insert_of_mem hj))

end Pythagorean.Concentration

