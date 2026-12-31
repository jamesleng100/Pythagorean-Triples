import Mathlib

/-!
# A common partition into intervals intersected with residue classes
-/

namespace Pythagorean.Cube

open Finset
open scoped Classical

abbrev Cells (Q b : ℕ) := Fin Q × Fin (b+1)

def tag (N b n : ℕ) := n*b / N

def chunk (N Q b : ℕ) (r : Cells Q b) :=
  (Icc 1 N).filter fun n => n % Q = r.1.val ∧ tag N b n = r.2.val

variable {N Q b n m : ℕ} {r : Cells Q b}

theorem tag_bound (h : n ≤ N) (b : ℕ) : tag N b n ≤ b := by
  by_cases hn : N = 0
  · simp [tag,hn]
  refine le_trans (Nat.div_le_div_right (Nat.mul_le_mul_right b h)) ?_
  rw [Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hn)]

theorem chunks_cover (hQ : 0 < Q) (N b : ℕ) :
    (univ.biUnion (chunk N Q b)) = Icc 1 N := by
  ext n
  constructor
  · intro hn
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hn
    exact (mem_filter.mp hi).1
  intro hn
  let i : Cells Q b :=
    (⟨n%Q,Nat.mod_lt _ hQ⟩,⟨tag N b n,Nat.lt_succ_of_le (tag_bound (mem_Icc.mp hn).2 b)⟩)
  exact mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨hn,rfl,rfl⟩⟩

theorem chunks_disjoint (N Q b : ℕ) :
    (↑(univ : Finset (Cells Q b)) : Set _).PairwiseDisjoint (chunk N Q b) := by
  intro i _ j _ hne
  apply Finset.disjoint_left.mpr
  intro a ha hb
  obtain ⟨_,h₁,h₂⟩ := mem_filter.mp ha
  obtain ⟨_,h₃,h₄⟩ := mem_filter.mp hb
  exact hne (Prod.ext (Fin.ext (h₁.symm.trans h₃)) (Fin.ext (h₂.symm.trans h₄)))

theorem chunk_length (hn : n ∈ chunk N Q b r) (hm : m ∈ chunk N Q b r) :
    n*b < m*b + N := by
  have hp : 0 < N := (mem_Icc.mp (mem_filter.mp hn).1).1.trans
    (mem_Icc.mp (mem_filter.mp hn).1).2
  have he : n*b/N = m*b/N := (mem_filter.mp hn).2.2.trans (mem_filter.mp hm).2.2.symm
  have h₁ := Nat.mod_add_div (n*b) N
  rw [he] at h₁
  have h₂ := Nat.mul_div_le (m*b) N
  have h₃ := Nat.mod_lt (n*b) hp
  omega

theorem chunk_progression (hQ : 0 < Q) (hn : n ∈ chunk N Q b r)
    (hm : m ∈ chunk N Q b r) (hle : m ≤ n) :
    ∃ a : ℕ, n = m + a*Q ∧ a*b ≤ N := by
  have he : n % Q = m % Q := (mem_filter.mp hn).2.1.trans (mem_filter.mp hm).2.1.symm
  have h₁ := Nat.mod_add_div n Q
  rw [he] at h₁
  have h₂ := Nat.mod_add_div m Q
  let a := n/Q - m/Q
  have ha : n = m+a*Q := by
    unfold a
    rw [Nat.sub_mul,mul_comm (n/Q),mul_comm (m/Q)]
    omega
  have h₃ := chunk_length hn hm
  rw [ha,add_mul] at h₃
  exact ⟨a,ha,(Nat.mul_le_mul_right b (Nat.le_mul_of_pos_right a hQ)).trans (by omega)⟩

end Pythagorean.Cube

