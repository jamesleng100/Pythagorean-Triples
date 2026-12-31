import Mathlib

/-!
# Covering a finite set of ordered levels by short ranges of mass

Large jumps are handled separately at the first level in each range.
-/

noncomputable section

namespace Pythagorean.Principal

open Finset
open scoped Classical

theorem buckets {d m : ℕ} (hm : 0 < m) (h : ℕ)
    (w : ℕ → ℝ) (hw : ∀ k, 0 ≤ w k) (hd : ∀ k, w k ≤ d) :
    ∃ a b : Fin (d*m+1) → ℕ, (∀ r, a r ≤ b r ∧ b r ≤ h ∧
      w (b r) - w (a r) ≤ 1 / (m : ℝ)) ∧ ∀ k ≤ h, ∃ r, a r ≤ k ∧ k ≤ b r := by
  let label := fun k => ⌊w k * m⌋₊
  have hl (k : ℕ) : label k ≤ d*m := by
    have hh := Nat.floor_mono (mul_le_mul_of_nonneg_right (hd k) (Nat.cast_nonneg m))
    simpa only [← Nat.cast_mul,Nat.floor_natCast] using hh
  let groupAt := fun r : Fin (d*m+1) => (range (h+1)).filter fun k => label k = r.val
  have hx (r : Fin (d*m+1)) : ∃ a b : ℕ, (a ≤ b ∧ b ≤ h ∧ w b - w a ≤ 1/(m:ℝ)) ∧
      ∀ k ∈ groupAt r, a ≤ k ∧ k ≤ b := by
    by_cases hs : (groupAt r).Nonempty
    · let a := (groupAt r).min' hs
      let b := (groupAt r).max' hs
      have ha : a ∈ groupAt r := min'_mem _ hs
      have hb : b ∈ groupAt r := max'_mem _ hs
      refine ⟨a,b,⟨min'_le _ _ hb,Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hb).1),?_⟩,
        fun k hk => ⟨min'_le _ _ hk,le_max' _ _ hk⟩⟩
      have he : label b = label a := (mem_filter.mp hb).2.trans (mem_filter.mp ha).2.symm
      have h₁ : (label a : ℝ) ≤ w a * m := Nat.floor_le (mul_nonneg (hw _) (by positivity))
      have h₂ : w b * m < (label b : ℝ) + 1 := Nat.lt_floor_add_one _
      rw [he] at h₂
      rw [le_div_iff₀ (by positivity : (0:ℝ) < m)]
      linarith
    exact ⟨0,0,⟨le_rfl,Nat.zero_le _,by rw [sub_self]; positivity⟩,fun k hk => (hs ⟨k,hk⟩).elim⟩
  choose a b hab hk using hx
  exact ⟨a,b,hab,fun k hkh => ⟨⟨_,Nat.lt_succ_of_le (hl k)⟩,hk _ k
    (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hkh),rfl⟩)⟩⟩

end Pythagorean.Principal

