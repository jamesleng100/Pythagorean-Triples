import Pythagorean.Grid

/-!
# One integer encoding the independent prime-power data
-/

noncomputable section

namespace Pythagorean.Sieve

open Finset
open scoped Function

def primes (Y : ℕ) := (range (Y+1)).filter Nat.Prime
abbrev AtPrime (Y : ℕ) := ↥(primes Y)

variable {Y : ℕ}

theorem prime (p : AtPrime Y) : p.val.Prime := (mem_filter.mp p.property).2
theorem at_most (p : AtPrime Y) : p.val ≤ Y :=
  Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp p.property).1)

def place {p : ℕ} (hp : p.Prime) (h : p ≤ Y) : AtPrime Y :=
  ⟨p,mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le h),hp⟩⟩

def power (p : AtPrime Y) : ℕ := p.val ^ (4*Y)
def modulus (Y : ℕ) := ∏ p : AtPrime Y, power p

theorem power_pos (p : AtPrime Y) : 0 < power p := pow_pos (prime p).pos _

instance powerNeZero (p : AtPrime Y) : NeZero (power p) := ⟨(power_pos p).ne'⟩

theorem modulus_pos (Y : ℕ) : 0 < modulus Y := prod_pos fun p _ => power_pos p

theorem low_modulus (p : AtPrime Y) : power p ∣ modulus Y :=
  dvd_prod_of_mem _ (mem_univ p)

theorem coprime : Set.Pairwise (Set.univ : Set (AtPrime Y)) (Nat.Coprime on power) := by
  intro p _ q _ h
  exact Nat.coprime_pow_primes _ _ (prime p) (prime q) (fun e => h (Subtype.ext e))

theorem crt_coprime : Set.Pairwise (↑(univ : Finset (AtPrime Y)) : Set (AtPrime Y))
    (Nat.Coprime on power) := by
  rw [coe_univ]
  exact coprime

def combined (f : AtPrime Y → ℕ) := Nat.chineseRemainderOfFinset f power univ
  (fun p _ => (power_pos p).ne') crt_coprime

def combine (f : AtPrime Y → ℕ) : ℕ := (combined f).val

theorem combine_at (f : AtPrime Y → ℕ) (p : AtPrime Y) :
    combine f ≡ f p [MOD power p] :=
  (combined f).property p (mem_univ _)

theorem combine_lt (f : AtPrime Y → ℕ) : combine f < modulus Y :=
  Nat.chineseRemainderOfFinset_lt_prod f power (fun p _ => (power_pos p).ne') crt_coprime

end Pythagorean.Sieve
