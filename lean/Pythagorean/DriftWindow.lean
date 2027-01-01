import Pythagorean.DriftRay
import Pythagorean.BandNormalize

/-!
# On the interior of the sampled polygon the rays stay in a compact window
-/

noncomputable section

namespace Pythagorean.Drift

open Gaussian Principal Bands Finset
open scoped Classical

variable {p q N : ℕ} {t : Turn p} {u : Turn q} {τ : ℝ} {z : Lattice}

def window (t : Turn p) (u : Turn q) (τ : ℝ) : Set ℝ :=
  {r | τ ≤ Y t r ∧ τ ≤ X t r - Y t r ∧ τ ≤ Y u r ∧ τ ≤ X u r - Y u r}

theorem window_inside (hτ : 0 < τ) (r) (hr : r ∈ window t u τ) :
    r ∈ Set.Ioo (lower t) (upper t) ∧ r ∈ Set.Ioo (lower u) (upper u) := by
  rw [inside_iff,inside_iff]
  exact ⟨⟨hτ.trans_le hr.1,sub_pos.mp (hτ.trans_le hr.2.1)⟩,
    hτ.trans_le hr.2.2.1,sub_pos.mp (hτ.trans_le hr.2.2.2)⟩

theorem compact_window (t : Turn p) (u : Turn q) (hτ : 0 < τ) :
    IsCompact (window t u τ) := by
  refine (isCompact_Icc (a := lower t) (b := upper t)).of_isClosed_subset ?_
    (fun r hr => Set.Ioo_subset_Icc_self (window_inside hτ r hr).1)
  simp only [window,Set.setOf_and,X,Y]
  repeat' first | apply IsClosed.inter | solve | apply isClosed_le <;> fun_prop

def ray (z : Lattice) := (z.2:ℝ) / z.1

def aff (a : Lattice) (r : ℝ) := (a.1:ℝ) + a.2*r

theorem dot_scaled (a : Lattice) (hz : 0 < (z.1:ℝ)) :
    (dot a z:ℝ) = aff a (ray z) * z.1 := by
  simp only [dot,Int.cast_add,Int.cast_mul,aff,ray]
  field_simp

theorem axis_pos (hz : z ∈ sample (forms t u) N) : 0 < (z.1:ℝ) := by
  have hi := (mem_filter.mp hz).2
  have hx : 0 < (t.apply z).1 := by
    change 0 < t.line .x z
    rw [t.linear]
    exact (hi ((false,false),false)).1
  have hy : 0 < (t.apply z).2 := by
    change 0 < t.line .y z
    rw [t.linear]
    exact (hi ((false,false),true)).1
  have hp : (0:ℤ) < p := by exact_mod_cast t.prime.pos
  have ha : (0:ℤ) < t.a := by exact_mod_cast t.pos
  have he : 0 < (p:ℤ) * z.1 := by
    change 0 < ((p:ℤ)*z.1,(p:ℤ)*z.2).1
    rw [← t.left]
    exact add_pos_of_pos_of_nonneg (mul_pos ha hx) (mul_nonneg (Int.natCast_nonneg _) hy.le)
  exact_mod_cast pos_of_mul_pos_right he hp.le

theorem aff_forms (t : Turn p) (u : Turn q) (j : Eight) (r : ℝ) :
    aff (forms t u j) r =
      let x := if j.1.1 then X u r else X t r
      let y := if j.1.1 then Y u r else Y t r
      if j.1.2 then (if j.2 then x+y else x-y) else (if j.2 then y else x) := by
  rcases j with ⟨⟨a,b⟩,c⟩
  cases a <;> cases b <;> cases c <;> simp [aff,forms,slot,Turn.coeff,X,Y] <;> ring

theorem sample_ray (hz : z ∈ sample (forms t u) N) (hτ : 0 < τ)
    (hi : Interior (forms t u) τ N z) : ray z ∈ window t u τ := by
  have hp := axis_pos hz
  have hu : (z.1:ℝ) ≤ N := by
    exact_mod_cast (mem_Icc.mp (mem_product.mp (mem_filter.mp hz).1).1).2
  have h (i : Eight) : τ ≤ aff (forms t u i) (ray z) := by
    apply le_of_mul_le_mul_right _ hp
    rw [← dot_scaled _ hp]
    exact (mul_le_mul_of_nonneg_left hu hτ.le).trans (hi i)
  simpa only [window,Set.mem_setOf_eq,aff_forms,Bool.false_eq_true,if_false,if_true] using
    And.intro (h ((false,false),true)) (And.intro (h ((false,true),false))
      (And.intro (h ((true,false),true)) (h ((true,true),false))))

theorem rate_eq (t : Turn p) (hz : 0 < (z.1:ℝ)) :
    rate t (ray z) = t.slope z := by
  have hx : ((t.apply z).1:ℝ) = X t (ray z) * z.1 := by
    change ((t.line .x z):ℝ) = _
    rw [t.linear]
    simpa [Turn.coeff,aff,X,sub_eq_add_neg] using dot_scaled (t.coeff .x) hz
  have hy : ((t.apply z).2:ℝ) = Y t (ray z) * z.1 := by
    change ((t.line .y z):ℝ) = _
    rw [t.linear]
    simpa [Turn.coeff,aff,Y] using dot_scaled (t.coeff .y) hz
  rw [Turn.slope,normSq,Int.cast_add,Int.cast_pow,Int.cast_pow,hx,hy,rate]
  rw [show ∀ x y a : ℝ, 2*(x*a)*(y*a) = 2*x*y*a^2 by intros; ring,
    mul_pow,mul_pow,← add_mul,mul_div_mul_right _ _ (pow_ne_zero 2 hz.ne')]

end Pythagorean.Drift

