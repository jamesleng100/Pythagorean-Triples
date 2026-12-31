import Pythagorean.FibreCount
import Pythagorean.Grid

/-!
# Uniform distribution on fixed arithmetic grids with a boundary error
-/

noncomputable section

namespace Pythagorean.Concentration

open Finset
open scoped Classical

variable {N d : ℕ}

abbrev Pair (d : ℕ) := ZMod d × ZMod d

def reduction (g : Grid) (d : ℕ) (x : Grid.Square N) : Pair d := (g.m x,g.n x)

def chunk (d : ℕ) (x : Fin (N+1)) : Fin (N/d + 1) :=
  ⟨x.val / d,Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.le_of_lt_succ x.isLt))⟩

theorem chunk_eq {x y : Fin (N+1)} (hc : chunk d x = chunk d y)
    (he : x.val ≡ y.val [MOD d]) : x = y := by
  have hh : x.val / d = y.val / d := congrArg Fin.val hc
  apply Fin.ext
  rw [← Nat.mod_add_div x.val d,← Nat.mod_add_div y.val d,hh,show x.val % d = y.val % d from he]

theorem linear_eq {Q : ℕ} (hQ : d.Coprime Q) {a b i j : ℕ}
    (he : Q * (a+i+1) + b ≡ Q * (a+j+1) + b [MOD d]) : i ≡ j [MOD d] := by
  have ht := Nat.ModEq.add_right_cancel' b he
  have hh := Nat.ModEq.cancel_left_of_coprime (show d.gcd Q = 1 from hQ) ht
  exact Nat.ModEq.add_left_cancel' a (Nat.ModEq.add_right_cancel' 1 hh)

theorem reduction_fibres (g : Grid) (h : d.Coprime g.Q) :
    Function.Injective fun x : Grid.Square N =>
      (reduction g d x,chunk d x.1,chunk d x.2) := by
  intro x y he
  obtain ⟨hr,hc⟩ := Prod.mk.inj he
  obtain ⟨hm,hn⟩ := Prod.mk.inj hr
  have h₁ := (ZMod.natCast_eq_natCast_iff _ _ _).mp hm
  have h₂ := (ZMod.natCast_eq_natCast_iff _ _ _).mp hn
  exact Prod.ext (chunk_eq (Prod.mk.inj hc).1 (linear_eq h h₁))
    (chunk_eq (Prod.mk.inj hc).2 (linear_eq h h₂))

theorem boundary_count [NeZero d] (hd : d ≤ N+1) :
    (Fintype.card (Pair d):ℝ) * Fintype.card (Fin (N/d+1) × Fin (N/d+1)) /
      Fintype.card (Grid.Square N) ≤ 1 + 3 * (d:ℝ) / (N+1) := by
  let n := (N:ℝ)+1
  let a := (↑(N/d) : ℝ)+1
  have hn : 0 < n := by unfold n; positivity
  have hd' : (d:ℝ) ≤ n := by unfold n; exact_mod_cast hd
  have hb : (d:ℝ) * a ≤ n + d := by
    unfold a n
    have hh : (d:ℝ) * ↑(N/d) ≤ N := by exact_mod_cast Nat.mul_div_le N d
    linarith
  have ha : 0 ≤ a := by unfold a; positivity
  simp only [Pair,Grid.Square,Fintype.card_prod,ZMod.card,Fintype.card_fin,
    Nat.cast_add,Nat.cast_mul,Nat.cast_one]
  change ((d:ℝ)*d) * (a*a) / (n*n) ≤ 1 + 3 * (d:ℝ) / n
  have ht := pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg d) ha) hb 2
  have hx := mul_le_mul_of_nonneg_left hd' (Nat.cast_nonneg d)
  field_simp
  nlinarith

theorem residue_estimate [NeZero d] (g : Grid) (h : d.Coprime g.Q) (hd : d ≤ N+1)
    (p : Pair d → Prop) :
    |avg (fun x : Grid.Square N => flag (p (reduction g d x))) - avg (fun t => flag (p t))| ≤
      3 * (d:ℝ) / (N+1) :=
  abs_error (f := reduction g d) (g := fun x => (chunk d x.1,chunk d x.2))
    (reduction_fibres g h) (by positivity) (boundary_count hd) p

end Pythagorean.Concentration
