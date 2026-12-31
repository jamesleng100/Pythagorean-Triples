import Pythagorean.ThinBlocks
import Pythagorean.PrimeMass
import Pythagorean.SparseUnion

/-!
# The reciprocal mass lost by avoiding short gaps
-/

noncomputable section

namespace Pythagorean.PrimeScale

open Finset Real
open scoped Classical

def missing (B : Set ℕ) (j : ℕ) := (block (16^j)).filter (· ∈ B)

theorem missing_mass {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ Y : ℕ, ∀ (B : Set ℕ),
      (∀ p q : ℕ, p.Prime → q.Prime → p ∉ B → q ∉ B →
        δ ≤ log (q:ℝ) - log p → log (q:ℝ) - log p ≤ ε → False) →
      ∀ j : ℕ, Y ≤ j → 2*(16:ℝ)^j ≤ ∑ p ∈ missing B j, log (p:ℝ) := by
  obtain ⟨δ,hδ,k,hk⟩ := thin_blocks he
  obtain ⟨l,hl⟩ := block_lower
  refine ⟨δ,hδ,max k l,?_⟩
  intro B hb j hj
  let m := 16^j
  have hm : j ≤ m := (Nat.lt_two_pow_self (n := j)).le.trans
    (Nat.pow_le_pow_left (by decide : 2 ≤ (16:ℕ)) j)
  have hh := hl m ((le_max_right k l).trans (hj.trans hm))
  let t := (block m).filter fun p => p ∉ B
  have hu (p) (hp : p ∈ t) := block_mem.mp (mem_filter.mp hp).1
  have hn : ¬ Gap δ ε t := by
    rintro ⟨p,hp,q,hq,hd,he'⟩
    exact hb p q (hu p hp).1 (hu q hq).1 (mem_filter.mp hp).2 (mem_filter.mp hq).2 hd he'
  have ht := hk m ((le_max_left k l).trans (hj.trans hm)) t hu hn
  rw [← sum_filter_add_sum_filter_not (block m) (· ∈ B)] at hh
  change 3*(m:ℝ) ≤ (∑ p ∈ missing B j, log (p:ℝ)) + ∑ p ∈ t, log (p:ℝ) at hh
  have : (m:ℝ) = 16^j := by unfold m; norm_cast
  linarith

theorem reciprocal_mass {B : Set ℕ} {j : ℕ}
    (h : 2*(16:ℝ)^j ≤ ∑ p ∈ missing B j, log (p:ℝ)) :
    1 / (128*((j:ℝ)+1)) ≤ ∑ p ∈ missing B j, 1/(p:ℝ) := by
  let M := (16:ℝ)^j
  have hm : 0 < M := by unfold M; positivity
  have hp (p) (hp : p ∈ missing B j) :
      log (p:ℝ) ≤ (256*((j:ℝ)+1)*M)*(1/(p:ℝ)) := by
    obtain ⟨h₁,_,h₃⟩ := block_mem.mp (mem_filter.mp hp).1
    have h₀ : 0 < (p:ℝ) := by exact_mod_cast h₁.pos
    have hh : (p:ℝ) ≤ 16*M := by unfold M; exact_mod_cast h₃
    have hv := Real.log_le_log h₀ hh
    rw [Real.log_mul (by norm_num) hm.ne',show M = 16^j from rfl,Real.log_pow] at hv
    have hx : log 16 ≤ 16 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 16)]
    have hu : log (p:ℝ) ≤ 16*((j:ℝ)+1) := by
      linarith [mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg (α := ℝ) j)]
    rw [← mul_div_assoc,mul_one,le_div_iff₀ h₀]
    exact (mul_le_mul hu hh h₀.le (by positivity)).trans_eq (by ring)
  have ht := h.trans (sum_le_sum hp)
  rw [← mul_sum] at ht
  rw [div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ hm
  change 2*M ≤ _ at ht
  linarith

end Pythagorean.PrimeScale

