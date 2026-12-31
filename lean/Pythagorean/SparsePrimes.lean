import Pythagorean.DivisorTest
import Pythagorean.LargeFactors

/-!
# Removing a set of primes with summable reciprocals

First fix the lower cutoff uniformly in the grid. For a particular
grid, choose an auxiliary cutoff to absorb its packing constant.
No uniform rate in the innermost limit is needed.
-/

noncomputable section

namespace Pythagorean.Concentration

open Finset Sieve Filter
open scoped Classical

def Sparse (B : Set ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ Y : ℕ, ∀ s : Finset ℕ,
    (∀ p ∈ s, Nat.Prime p ∧ p ∈ B ∧ Y < p) → (∑ p ∈ s, 1/(p:ℝ)) < ε

def exceptional (B : Set ℕ) (Y : ℕ) (a : Param) :=
  ∃ p : ℕ, p.Prime ∧ p ∈ B ∧ Y < p ∧ Hits p a

variable {B : Set ℕ} {Y N : ℕ}

theorem hit_cover (g : Grid) (N : ℕ) (B : Set ℕ) (Y : ℕ) :
    ∃ s : Finset ℕ, (∀ p ∈ s, Nat.Prime p ∧ p ∈ B ∧ Y < p) ∧
      avg (fun x : Grid.Square N => flag (exceptional B Y (g.shape x))) ≤
        ∑ p ∈ s, avg (fun x : Grid.Square N => flag (Hits p (g.shape x))) := by
  let E := fun x : Grid.Square N => exceptional B Y (g.shape x)
  have hex (x) : ∃ p : ℕ, E x → p.Prime ∧ p ∈ B ∧ Y < p ∧ Hits p (g.shape x) := by
    by_cases hx : E x
    · exact ⟨hx.choose,fun _ => hx.choose_spec⟩
    · exact ⟨0,fun he => (hx he).elim⟩
  choose p hp using hex
  let s := (univ.filter E).image p
  refine ⟨s,?_,?_⟩
  · intro q hq
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hq
    obtain ⟨ht,hb,hy,_⟩ := hp x (mem_filter.mp hx).2
    exact ⟨ht,hb,hy⟩
  · rw [← avg_sum s (fun q x => flag (Hits q (g.shape x)))]
    apply avg_mono
    intro x
    by_cases hx : E x
    · have hm : p x ∈ s := mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,hx⟩)
      refine le_trans ?_ (single_le_sum (f := fun q => flag (Hits q (g.shape x)))
        (fun _ _ => (flag_bounds _).1) hm)
      simp [flag,show exceptional B Y (g.shape x) from hx,(hp x hx).2.2.2]
    · rw [flag,if_neg hx]
      exact sum_nonneg fun _ _ => (flag_bounds _).1

theorem sparse_grid (h : Sparse B) {ε : ℝ} (he : 0 < ε) :
    ∃ b, ∀ Y ≥ b, ∀ g : Grid, g.Q = modulus Y → ∀ᶠ N in atTop,
      avg (fun x : Grid.Square N => flag (exceptional B Y (g.shape x))) ≤ ε := by
  obtain ⟨a,ha⟩ := h (ε/52) (by positivity)
  refine ⟨max a 2,fun Y hy g hg => ?_⟩
  have hc : 0 < 6 * packing g.size := by unfold packing; positivity
  obtain ⟨k,hk⟩ := h (ε/(6*packing g.size)) (by positivity)
  filter_upwards [eventually_ge_atTop (k^2)] with N hn
  obtain ⟨s,hs,hh⟩ := hit_cover g N B Y
  let L := s.filter (· ≤ k)
  let H := s.filter (fun p => ¬p ≤ k)
  have h₁ : (∑ p ∈ L, avg (fun x : Grid.Square N => flag (Hits p (g.shape x)))) ≤ ε/2 := by
    have hL := ha L (fun p hp => by
      obtain ⟨hp',hb⟩ := mem_filter.mp hp
      obtain ⟨ht,hb',hle⟩ := hs p hp'
      exact ⟨ht,hb',((max_le_iff.mp hy).1).trans_lt hle⟩)
    refine le_trans (b := 26 * (∑ p ∈ L, 1/(p:ℝ))) ?_ (by linarith)
    rw [mul_sum]
    apply sum_le_sum
    intro p hp
    obtain ⟨hp',hb⟩ := mem_filter.mp hp
    obtain ⟨ht,_,hle⟩ := hs p hp'
    have : Fact p.Prime := ⟨ht⟩
    have hu : p.Coprime g.Q := hg.symm ▸ prime_above ht hle
    rw [← mul_div_assoc,mul_one]
    exact hit_small ((max_le_iff.mp hy).2.trans_lt hle) g hu
      ((Nat.pow_le_pow_left hb 2).trans (hn.trans (Nat.le_succ _)))
  have h₂ : (∑ p ∈ H, avg (fun x : Grid.Square N => flag (Hits p (g.shape x)))) ≤ ε/2 := by
    have hH := hk H (fun p hp => by
      obtain ⟨hp',hb⟩ := mem_filter.mp hp
      obtain ⟨ht,hb',_⟩ := hs p hp'
      exact ⟨ht,hb',lt_of_not_ge hb⟩)
    have hh' := (lt_div_iff₀' hc).mp hH
    refine le_trans (b := (3 * packing g.size) * (∑ p ∈ H, 1/(p:ℝ))) ?_ (by linarith)
    rw [mul_sum]
    apply sum_le_sum
    intro p hp
    obtain ⟨ht,_,hle⟩ := hs p (mem_filter.mp hp).1
    have : Fact p.Prime := ⟨ht⟩
    have hu : p.Coprime g.Q := hg.symm ▸ prime_above ht hle
    rw [← mul_div_assoc,mul_one]
    exact hit_large ((max_le_iff.mp hy).2.trans_lt hle) g hu N
  refine hh.trans ?_
  rw [← sum_filter_add_sum_filter_not s (· ≤ k)]
  exact (add_le_add h₁ h₂).trans (by linarith)

end Pythagorean.Concentration

