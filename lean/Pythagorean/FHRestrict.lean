import Pythagorean.FHTwist
import Pythagorean.FHTriangle

/-!
# The wraparound identity for a restriction to a shorter cycle
-/

noncomputable section

namespace Pythagorean.Cube.FH

open Filter Finset Sieve Concentration
open scoped Topology ComplexConjugate

variable {N M H : ℕ} [NeZero N] [NeZero M]

def trim (N H : ℕ) [NeZero N] (f : ZMod M → ℂ) : ZMod N → ℂ :=
  cut H N (fun n => f n)

omit [NeZero M] in
theorem trim_disk {f : ZMod M → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) (x : ZMod N) :
    ‖trim N H f x‖ ≤ 1 := cut_bound (fun n _ => hf n) x

def lift (M : ℕ) (t : ZMod N) := (t.val:ZMod M)

theorem place_shift (x t : ZMod N) :
    place (x+t) = if place x + t.val ≤ N then place x + t.val else place x + t.val - N := by
  obtain ⟨hx,hn⟩ := mem_Icc.mp (place_mem x)
  have ht := ZMod.val_lt t
  have he : (↑(place x + t.val) : ZMod N) = x+t := by
    rw [Nat.cast_add,cast_place,ZMod.natCast_zmod_val]
  split
  · rw [← he]
    exact place_cast (mem_Icc.mpr ⟨by omega,by omega⟩)
  have he' : (↑(place x + t.val - N) : ZMod N) = x+t := by
    rw [Nat.cast_sub (by omega),ZMod.natCast_self,sub_zero,he]
  exact he' ▸ place_cast (M := N) (n := place x + t.val - N) (mem_Icc.mpr ⟨by omega,by omega⟩)

omit [NeZero M] in
/-- The wrapped interval is a difference of two prefixes. -/
theorem trim_diff (h : H ≤ N) (f : ZMod M → ℂ) (t : ZMod N) :
    diff t (trim N H f) =
      trim N (H-t.val) (diff (lift M t) f) +
       (trim N H (diff (lift M t - (N:ZMod M)) f) -
         trim N (min H (N-t.val)) (diff (lift M t - (N:ZMod M)) f)) := by
  funext x
  obtain ⟨hp,hx⟩ := mem_Icc.mp (place_mem x)
  have ht := ZMod.val_lt t
  simp only [trim,diff,cut,place_shift,Pi.add_apply,Pi.sub_apply,lift]
  by_cases ha : place x + t.val ≤ N
  · rw [if_pos ha,Nat.cast_add]
    by_cases hb : place x + t.val ≤ H
    · simp only [if_pos hb,if_pos (show place x ≤ H by omega),if_pos (show place x ≤ H-t.val by omega),
        if_pos (show place x ≤ min H (N-t.val) by omega),sub_self,add_zero]
    rw [if_neg hb,if_neg (show ¬place x ≤ H-t.val by omega),zero_mul,zero_add]
    have he : place x ≤ min H (N-t.val) ↔ place x ≤ H := by omega
    simp only [he,sub_self]
  rw [if_neg ha,if_neg (show ¬place x ≤ H-t.val by omega),
    if_neg (show ¬place x ≤ min H (N-t.val) by omega),zero_add,sub_zero]
  by_cases hb : place x ≤ H
  · simp only [if_pos hb,if_pos (show place x+t.val-N ≤ H by omega)]
    rw [Nat.cast_sub (by omega),Nat.cast_add,add_sub_assoc]
  simp only [if_neg hb,map_zero,mul_zero]

theorem lift_avg (h : N ≤ M) (hu : M ≤ 2*N) (b : ZMod M) (g : ZMod M → ℝ)
    (hg : ∀ x, 0 ≤ g x) : avg (fun t : ZMod N => g (lift M t - b)) ≤ 2 * avg g := by
  have hi : Function.Injective (fun t : ZMod N => lift M t - b) := by
    intro x y he
    have ht := congrArg ZMod.val (sub_left_inj.mp he)
    rw [lift,lift,ZMod.val_natCast_of_lt ((ZMod.val_lt x).trans_le h),
      ZMod.val_natCast_of_lt ((ZMod.val_lt y).trans_le h)] at ht
    exact ZMod.val_injective _ ht
  have hn : 0 < (N:ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hm : 0 < (M:ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
  have hs : (∑ t : ZMod N, g (lift M t - b)) ≤ ∑ x, g x := by
    rw [← sum_image hi.injOn]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ => hg x
  rw [avg,avg,ZMod.card,ZMod.card,← mul_div_assoc,div_le_div_iff₀ hn hm]
  have ht : (M:ℝ) ≤ 2*N := by exact_mod_cast hu
  exact (mul_le_mul hs ht hm.le (sum_nonneg fun _ _ => hg _)).trans_eq (by ring)

end Pythagorean.Cube.FH

