import Pythagorean.EightLines

/-!
# Pairwise nonproportionality of the eight integral linear forms

A vanishing determinant would make the product of the squared
lengths a square. A prime norm from the first rotation divides that
product exactly once.
-/

noncomputable section

namespace Pythagorean.Gaussian

open Slot

def dot (a b : Lattice) := a.1*b.1 + a.2*b.2
def det (a b : Lattice) := a.1*b.2 - a.2*b.1

def factor : Slot → ℕ
  | x | y => 1
  | minus | plus => 2

namespace Turn

variable {p q : ℕ} (t : Turn p) (u : Turn q)

def coeff : Slot → Lattice
  | x => (t.a,-(t.b:ℤ))
  | y => (t.b,t.a)
  | minus => ((t.a:ℤ)-t.b,-(t.b:ℤ)-t.a)
  | plus => ((t.a:ℤ)+t.b,(t.a:ℤ)-t.b)

theorem linear (i : Slot) (z : Lattice) : t.line i z = dot (t.coeff i) z := by
  cases i <;> simp only [line,apply,coeff,dot] <;> ring

theorem length (i : Slot) : normSq (t.coeff i) = (p:ℤ) * factor i := by
  rw [← t.norm_int]
  cases i <;> simp only [normSq,coeff,factor,Nat.cast_one,Nat.cast_ofNat] <;> ring

theorem same_turn (i j : Slot) (hne : i ≠ j) : det (t.coeff i) (t.coeff j) ≠ 0 := by
  have hn : (0:ℤ) < p := by exact_mod_cast t.prime.pos
  have ht := t.norm_int
  cases i <;> cases j <;> first | exact (hne rfl).elim | simp only [det,coeff,ne_eq]; intro h; nlinarith

theorem cannot_divide (i : Slot) (hp : 2 < p) : ¬ p ∣ factor i :=
  Nat.not_dvd_of_pos_of_lt (by cases i <;> decide) (by cases i <;> simp [factor] <;> omega)

theorem distinct_turns (h : p ≠ q) (i j : Slot) : det (t.coeff i) (u.coeff j) ≠ 0 := by
  intro he
  have hh (a b : Lattice) : normSq a * normSq b = (dot a b)^2 + (det a b)^2 := by
    unfold normSq dot det
    ring
  have hs := hh (t.coeff i) (u.coeff j)
  rw [he,zero_pow (by decide : (2:ℕ) ≠ 0),add_zero,t.length,u.length] at hs
  let d := (dot (t.coeff i) (u.coeff j)).natAbs
  have hd : p * (factor i * (q * factor j)) = d^2 := by
    rw [← mul_assoc]
    have h' := congrArg Int.natAbs hs
    simpa only [Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_pow,d] using h'
  have hp : p ∣ d := t.prime.dvd_of_dvd_pow (hd ▸ dvd_mul_right p (factor i * (q * factor j)))
  have h₂ : p^2 ∣ d^2 := pow_dvd_pow_of_dvd hp 2
  rw [← hd,sq] at h₂
  have h₃ := Nat.dvd_of_mul_dvd_mul_left t.prime.pos h₂
  rcases t.prime.dvd_mul.mp h₃ with ha|hb
  · exact cannot_divide i t.large ha
  rcases t.prime.dvd_mul.mp hb with hc|hc
  · exact h ((Nat.prime_dvd_prime_iff_eq t.prime u.prime).mp hc)
  exact cannot_divide j t.large hc

end Turn

end Pythagorean.Gaussian

