import Pythagorean.SplitNorm
import Pythagorean.OddSquare

/-!
# Uniform bounds for the local densities at p and p²
-/

noncomputable section

namespace Pythagorean.Concentration

open Finset
open scoped Classical

theorem two_roots {d : ℕ} [NeZero d] {f : ZMod d → Prop}
    (h : ∀ x y, f x → f y → x = y ∨ x = -y) :
    avg (fun x => flag (f x)) ≤ 2 / (d:ℝ) := by
  let s := univ.filter f
  have hc : s.card ≤ 2 := by
    by_cases hs : s.Nonempty
    · obtain ⟨y,hy⟩ := hs
      have ht : s ⊆ {y,-y} := by
        intro x hx
        simpa only [mem_insert,mem_singleton] using h x y (mem_filter.mp hx).2 (mem_filter.mp hy).2
      exact (card_le_card ht).trans (by simpa using card_insert_le y ({-y} : Finset (ZMod d)))
    rw [not_nonempty_iff_eq_empty.mp hs,card_empty]
    exact Nat.zero_le _
  rw [avg_flag,ZMod.card]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hc) (Nat.cast_nonneg _)

theorem row_count {d : ℕ} [NeZero d] {P : Pair d → Prop}
    (h : ∀ x y b, P (x,b) → P (y,b) → x = y ∨ x = -y) :
    avg (fun t => flag (P t)) ≤ 2 / (d:ℝ) := by
  rw [← avg_equiv (Equiv.prodComm (ZMod d) (ZMod d)),avg_prod]
  exact avg_le fun b => two_roots fun x y hx hy => h x y b hx hy

namespace Form

variable {p : ℕ} [Fact p.Prime] (f : Form)

theorem prime_density : f.density p ≤ 2 / (p:ℝ) := by
  apply row_count
  intro x y b hx hy
  have hh : x^2 = y^2 := Eq.trans (show x^2 = f.sign * b^2 from hx)
    (show y^2 = f.sign * b^2 from hy).symm
  exact sq_eq_sq_iff_eq_or_eq_neg.mp hh

theorem sign_reduction (p : ℕ) : red p (f.sign) = (f.sign : ZMod p) := by
  cases f <;> simp [sign]

theorem sign_nonzero : (f.sign : ZMod p) ≠ 0 := by
  cases f <;> simp [sign]

theorem singular {t : Pair (p^2)} (hz : f.zero t) (h : red p t.1 = 0) :
    red p t.2 = 0 := by
  have hh := congrArg (red p) (show t.1^2 = f.sign*t.2^2 from hz)
  rw [map_pow,h,zero_pow (by decide : (2:ℕ) ≠ 0),map_mul,map_pow,sign_reduction] at hh
  exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hh.symm).resolve_left f.sign_nonzero)

theorem square_density (hp : 2 < p) : f.density (p^2) ≤ 3 / (p:ℝ)^2 := by
  let P := fun t : Pair (p^2) => f.zero t ∧ red p t.1 ≠ 0
  let a := fun x : ZMod (p^2) => flag (red p x = 0)
  have hr : avg (fun t => flag (P t)) ≤ 2 / (↑(p^2) : ℝ) := by
    apply row_count
    intro x y b hx hy
    have he : x^2 = y^2 := Eq.trans (show x^2 = f.sign * b^2 from hx.1)
      (show y^2 = f.sign * b^2 from hy.1).symm
    exact same_square hp hx.2 he
  have hu (t : Pair (p^2)) : flag (f.zero t) ≤ flag (P t) + a t.1 * a t.2 := by
    by_cases ht : f.zero t
    · by_cases h : red p t.1 = 0
      · simp [a,flag,P,ht,h,f.singular ht h]
      · simp [a,flag,P,ht,h]
    · have hh : 0 ≤ a t.1 * a t.2 := mul_nonneg (flag_bounds _).1 (flag_bounds _).1
      simpa [P,flag,ht] using hh
  refine (avg_mono hu).trans ?_
  rw [avg_add,avg_independent a a]
  have hh := mul_self_le_mul_self (show 0 ≤ avg a from avg_nonneg fun _ => (flag_bounds _).1)
    (show avg a ≤ 1 / (p:ℝ) from reduction_kernel)
  rw [Nat.cast_pow] at hr
  refine (add_le_add hr hh).trans_eq ?_
  rw [← sq,div_pow,one_pow,← add_div]
  norm_num

end Form

end Pythagorean.Concentration
