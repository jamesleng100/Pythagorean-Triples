import Pythagorean.UnitGenerator
import Pythagorean.ProfileTruncate

/-!
# Compatible choices of coset representatives and principal-unit exponents
-/

noncomputable section

namespace Pythagorean.Profiles

open Finset
open scoped Classical

variable {p H ℓ n : ℕ}

theorem sections_exist (p H : ℕ) :
    ∃ (rep : (ZMod (p^2))ˣ → (ZMod (p^H))ˣ) (e : (ZMod (p^H))ˣ → ℕ),
      ∀ (hp : p.Prime) (hh : 2 ≤ H) x,
        x = rep (ZMod.unitsMap (pow_dvd_pow p hh) x) * generator hp H ^ e x := by
  by_cases h : p.Prime ∧ 2 ≤ H
  · obtain ⟨rep,e,he⟩ := unit_split h.1 h.2
    exact ⟨rep,e,fun _ _ => he⟩
  exact ⟨fun _ => 1,fun _ => 0,fun hp hh => (h ⟨hp,hh⟩).elim⟩

def sectionAt (p H : ℕ) := (sections_exist p H).choose

def unitTime (p H : ℕ) := (sections_exist p H).choose_spec.choose

def clock (p H n : ℕ) := unitTime p H (localUnit p H n)

theorem section_rule (hp : p.Prime) (hh : 2 ≤ H) (x : (ZMod (p^H))ˣ) :
    x = sectionAt p H (ZMod.unitsMap (pow_dvd_pow p hh) x) *
      generator hp H ^ unitTime p H x :=
  (sections_exist p H).choose_spec.choose_spec hp hh x

theorem section_product (hp : p.Prime) (hh : 2 ≤ H) (hn : 0 < n) :
    localUnit p H n =
      sectionAt p H (localUnit p 2 n) * generator hp H ^ clock p H n := by
  simpa only [localUnit_cast hp hn hh,clock] using section_rule hp hh (localUnit p H n)

theorem generator_trivial (hp : p.Prime) (hl : ℓ.Prime) (hne : p ≠ ℓ) (hh : 2 ≤ H)
    (χ : (ZMod (p^H))ˣ →* Circle) (hχ : ∀ x, ∃ a : ℕ, χ x ^ (ℓ^a) = 1) :
    χ (generator hp H) = 1 := by
  have hd := orderOf_dvd_iff_pow_eq_one.mpr (show χ (generator hp H) ^ (p^(H-2)) = 1 by
    rw [← map_pow,← generator_order hp hh,pow_orderOf_eq_one,map_one])
  obtain ⟨a,ha⟩ := hχ (generator hp H)
  have he := Nat.dvd_gcd hd (orderOf_dvd_iff_pow_eq_one.mpr ha)
  rw [(Nat.coprime_pow_primes _ _ hp hl hne).gcd_eq_one] at he
  exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one he)

end Pythagorean.Profiles

