import Pythagorean.Chinese
import Pythagorean.GridLaw

/-!
# Sampling two independent blocks of primes

A draw gives one exponent and one unit at every prime. Unused
coordinates above K have no effect on the residue.
-/

noncomputable section

namespace Pythagorean.Sieve

open Finset Filter
open scoped Classical

structure Scales where
  R : ℕ
  K : ℕ
  Y : ℕ
  low : 6 < R
  mid : R < K
  high : K < Y

def levels (r k y : ℕ) : Scales :=
  ⟨r+7,r+8+k,r+9+k+y,by omega,by omega,by omega⟩

namespace Scales

variable (s : Scales)

def width (p : AtPrime s.Y) := if p.val ≤ s.R then s.R else s.K
theorem width_bounds (p : AtPrime s.Y) : 6 < s.width p ∧ s.width p < s.Y := by
  have := s.low
  have := s.mid
  have := s.high
  unfold width
  split <;> omega

instance widthNeZero (p : AtPrime s.Y) : NeZero (s.width p) :=
  ⟨by have := (s.width_bounds p).1; omega⟩

abbrev Draw := ∀ p : AtPrime s.Y, Fin (s.width p) × (ZMod (power p))ˣ

def exponent (d : s.Draw) (p : AtPrime s.Y) :=
  s.width p + (d p).1.val + if p.val = 2 then 0 else 1

theorem exponent_bounds (d : s.Draw) (p : AtPrime s.Y) :
    s.width p ≤ s.exponent d p ∧ s.exponent d p ≤ 2 * s.width p := by
  have := (d p).1.isLt
  unfold exponent
  split <;> omega

def unit (d : s.Draw) (p : AtPrime s.Y) := ((d p).2.val).val

def residue (d : s.Draw) (p : AtPrime s.Y) : ℕ :=
  if p.val ≤ s.R then p.val ^ s.exponent d p * s.unit d p
  else if p.val ≤ s.K then 1 + p.val ^ s.exponent d p * s.unit d p
  else 2

def grid (d : s.Draw) (A B : ℕ) (h : B ≤ A) : Grid :=
  ⟨modulus s.Y,combine (s.residue d),combine_lt _,A,B,h⟩

theorem realized_m (d : s.Draw) {A B : ℕ} (h : B ≤ A) {N} (x : Grid.Square N)
    (p : AtPrime s.Y) : ((s.grid d A B h).shape x).m ≡ 1 [MOD power p] :=
  ((s.grid d A B h).first_residue x).of_dvd (low_modulus p)

theorem realized_n (d : s.Draw) {A B : ℕ} (h : B ≤ A) {N} (x : Grid.Square N)
    (p : AtPrime s.Y) :
    ((s.grid d A B h).shape x).n ≡ s.residue d p [MOD power p] :=
  (((s.grid d A B h).second_residue x).of_dvd (low_modulus p)).trans (combine_at _ p)

variable {J : Type} [Fintype J] [Nonempty J]

def law (A : J → ℕ) (B : ℕ) (h : ∀ j, B ≤ A j) : ℕ → Weights :=
  Grid.mixture fun z : J × s.Draw => s.grid z.2 (A z.1) B (h z.1)

theorem law_bound (A : J → ℕ) (B : ℕ) (h : ∀ j, B ≤ A j) : GridBound (s.law A B h) atTop :=
  Grid.grid_bound _

end Scales

end Pythagorean.Sieve
