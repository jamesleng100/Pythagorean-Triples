import Pythagorean.MissingBlock

/-!
# Two nearby primes outside a set of finite reciprocal sum

The lower bound on their logarithmic separation is chosen before
the exceptional set is specified.
-/

noncomputable section

namespace Pythagorean.PrimeScale

open Real Finset Concentration
open scoped Classical

theorem disjoint_blocks (B : Set ℕ) {i j : ℕ} (h : i < j) :
    Disjoint (missing B i) (missing B j) := by
  refine disjoint_left.mpr fun p hp hp' => ?_
  have h₁ := (block_mem.mp (mem_filter.mp hp).1).2.2
  have h₂ := (block_mem.mp (mem_filter.mp hp').1).2.1
  rw [← pow_succ'] at h₁
  exact h₂.not_ge (h₁.trans (Nat.pow_le_pow_right (by decide) h))

theorem prime_gap {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ B : Set ℕ, Sparse B →
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ∉ B ∧ q ∉ B ∧
        δ ≤ log (q:ℝ) - log p ∧ log (q:ℝ) - log p ≤ ε := by
  obtain ⟨δ,hδ,Y,hY⟩ := missing_mass he
  refine ⟨δ,hδ,?_⟩
  intro B hb
  by_contra hn
  have ht := hY B (fun p q hp hq hp' hq' h₁ h₂ => hn ⟨p,q,hp,hq,hp',hq',h₁,h₂⟩)
  obtain ⟨Z,hZ⟩ := hb (1/256) (by norm_num)
  let n := Y + Z + 1
  have hn' : 0 < n := by unfold n; omega
  let t := range n
  let A := fun i => missing B (n+i)
  have hh : (t : Set ℕ).PairwiseDisjoint A := by
    intro i _ j _ hij
    rcases lt_or_gt_of_ne hij with h|h
    · exact disjoint_blocks B (Nat.add_lt_add_left h n)
    exact (disjoint_blocks B (Nat.add_lt_add_left h n)).symm
  have hl : ∑ p ∈ t.biUnion A, 1/(p:ℝ) < 1/256 := by
    apply hZ
    intro p hp
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hp
    obtain ⟨hp₁,hp₂⟩ := mem_filter.mp hi
    obtain ⟨h₁,h₂,_⟩ := block_mem.mp hp₁
    have hu : n+i ≤ (16:ℕ)^(n+i) := (Nat.lt_two_pow_self (n := n+i)).le.trans
      (Nat.pow_le_pow_left (by decide : 2 ≤ (16:ℕ)) _)
    exact ⟨h₁,hp₂,lt_of_le_of_lt ((show Z ≤ n+i by unfold n; omega).trans hu) h₂⟩
  rw [sum_biUnion hh] at hl
  have hu (i : ℕ) (hi : i ∈ t) :
      1/(256*(n:ℝ)) ≤ ∑ p ∈ A i, 1/(p:ℝ) := by
    refine le_trans ?_ (reciprocal_mass (ht (n+i) (by unfold n; omega)))
    apply one_div_le_one_div_of_le (by positivity)
    have hi' : n+i+1 ≤ 2*n := by have := mem_range.mp hi; omega
    have hi'' : (n:ℝ) + i + 1 ≤ 2*n := by exact_mod_cast hi'
    push_cast
    linarith
  have hv := (sum_le_sum hu).trans_lt hl
  rw [sum_const,nsmul_eq_mul,show t.card = n from card_range n] at hv
  have hz : (n:ℝ)*(1/(256*(n:ℝ))) = 1/256 := by field_simp
  exact hv.ne hz

end Pythagorean.PrimeScale

