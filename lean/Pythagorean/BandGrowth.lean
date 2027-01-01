import Pythagorean.OverlapCount
import Pythagorean.AdditiveInput

/-!
# Slow growth of the most populated level interval in a box

Use the finite boxes from the spectral construction. Bounding the
growth of the largest slice, in place of the whole box, controls the
size of a Fourier majorant without a bound on the actual defects.
-/

noncomputable section

namespace Pythagorean.Bands

open Spectrum Finset Filter
open scoped Classical Topology

def band (U : D → ℝ) (A : Finset D) (R a : ℝ) :=
  A.filter (fun x => |U x - a| ≤ R)

theorem peak_exists (U : D → ℝ) (A : Finset D) (R : ℝ) :
    ∃ m : ℕ, (∃ a : ℝ, (band U A R a).card = m) ∧ ∀ a, (band U A R a).card ≤ m := by
  let t := (range (A.card+1)).filter fun m => ∃ a, (band U A R a).card = m
  have ht (a : ℝ) : (band U A R a).card ∈ t := mem_filter.mpr
    ⟨mem_range.mpr (Nat.lt_succ_of_le (card_filter_le _ _)),a,rfl⟩
  have hn : t.Nonempty := ⟨_,ht 0⟩
  exact ⟨t.max' hn,(mem_filter.mp (t.max'_mem hn)).2,fun a => le_max' _ _ (ht a)⟩

def peak (U : D → ℝ) (A : Finset D) (R : ℝ) := (peak_exists U A R).choose

theorem peak_attained (U : D → ℝ) (A : Finset D) (R : ℝ) :
    ∃ a, (band U A R a).card = peak U A R :=
  (peak_exists U A R).choose_spec.1

theorem peak_dominates (U : D → ℝ) (A : Finset D) (R a : ℝ) :
    (band U A R a).card ≤ peak U A R :=
  (peak_exists U A R).choose_spec.2 a

variable {R : ℝ}

theorem peak_step {I : Type} [Fintype I] (a : I → D) (U : D → ℝ) (hr : 0 ≤ R) :
    ∃ n : ℕ, 0 < peak U (box a n) R ∧
      peak U (box a (n+1)) R ≤ 2 * peak U (box a n) R := by
  let m := fun n => peak U (box a n) R
  have hp (n) (hn : 0 < n) : 0 < m n := by
    obtain ⟨x,hx⟩ := card_pos.mp (box_pos a hn)
    exact (card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,by simpa using hr⟩⟩).trans_le
      (peak_dominates U _ R (U x))
  have hu (n) : m n ≤ n ^ Fintype.card I := by
    obtain ⟨b,hb⟩ := peak_attained U (box a n) R
    exact hb.symm.trans_le ((card_filter_le _ _).trans (box_size _ _))
  by_contra! hg
  have hs (n : ℕ) (hn : 0 < n) : 2^n ≤ 2 * m n := by
    induction n with
    | zero => omega
    | succ n ih =>
      by_cases h : n = 0
      · subst n
        change 2^1 ≤ 2 * m 1
        rw [pow_one]
        exact Nat.le_mul_of_pos_right _ (hp 1 one_pos)
      rw [pow_succ']
      exact Nat.mul_le_mul_left _ ((ih (by omega)).trans (hg n (hp n (by omega))).le)
  have ht := tendsto_pow_const_div_const_pow_of_one_lt (Fintype.card I)
    (by norm_num : (1:ℝ) < 2)
  obtain ⟨n,hn,h⟩ := ((eventually_gt_atTop 0).and
    (ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)))).exists
  have he : (2:ℝ)^n ≤ 2 * (n:ℝ)^Fintype.card I := by
    exact_mod_cast (hs n hn).trans (Nat.mul_le_mul_left _ (hu n))
  have hh := (div_lt_iff₀ (by positivity)).mp h
  linarith only [hh,he]

end Pythagorean.Bands

