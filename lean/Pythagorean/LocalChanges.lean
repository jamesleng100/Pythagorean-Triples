import Pythagorean.LocalCharacter
import Pythagorean.MiddleMean

/-!
# Changing finitely many prime values preserves local continuity
-/

noncomputable section

namespace Pythagorean.Spectrum

open Sieve

variable {χ ψ : D →* Circle} {R : ℕ}

theorem agree_on_units (h : ∀ p : ℕ, p.Prime → R < p → χ (posNat p) = ψ (posNat p))
    (a : ℕ) (ha : 0 < a) (hc : a.Coprime R.factorial) :
    χ (posNat a) = ψ (posNat a) := by
  have hh (p) (hp : p ∈ a.primeFactorsList) : χ (posNat p) = ψ (posNat p) := by
    have h₁ := Nat.prime_of_mem_primeFactorsList hp
    have h₂ := Nat.dvd_of_mem_primeFactorsList hp
    apply h _ h₁
    by_contra! hn
    exact (Nat.Prime.not_coprime_iff_dvd.mpr
      ⟨p,h₁,h₂,Nat.dvd_factorial h₁.pos hn⟩) hc
  have he (l : List ℕ) (hl : ∀ p ∈ l, χ (posNat p) = ψ (posNat p)) (hp : 0 < l.prod) :
      χ (posNat l.prod) = ψ (posNat l.prod) := by
    induction l with
    | nil =>
      have h₁ : posNat 1 = 1 := by
        apply Subtype.ext
        rw [posNat_val Nat.zero_lt_one]
        exact Nat.cast_one
      simp [h₁]
    | cons p l ih =>
      rw [List.prod_cons] at hp
      have h₁ : 0 < p := Nat.pos_of_ne_zero fun he => by simp [he] at hp
      have h₂ : 0 < l.prod := Nat.pos_of_ne_zero fun he => by simp [he] at hp
      rw [List.prod_cons,posNat_mul h₁ h₂,map_mul,map_mul,hl p (by simp),
        ih (fun a ha => hl a (by simp [ha])) h₂]
  have hs := he _ hh (by rwa [Nat.prod_primeFactorsList ha.ne'])
  rwa [Nat.prod_primeFactorsList ha.ne'] at hs

theorem LocalCharacter.change_primes (hl : LocalCharacter ψ)
    (h : ∀ p : ℕ, p.Prime → R < p → χ (posNat p) = ψ (posNat p)) :
    LocalCharacter χ := by
  intro ε hε
  obtain ⟨d,e,hd,hh⟩ := hl ε hε
  refine ⟨d * R.factorial,e,mul_pos hd (Nat.factorial_pos R),?_⟩
  rintro a b ⟨ha,hb,hc,hm,h₁,h₂⟩
  have hau : a.Coprime (d * R.factorial) := by
    rw [Nat.coprime_iff_gcd_eq_one,hm.gcd_eq]
    exact hc
  have hq := hh a b ⟨ha,hb,hc.of_dvd_right (dvd_mul_right _ _),
    hm.of_dvd (dvd_mul_right _ _),h₁,h₂⟩
  rw [map_div,agree_on_units h a ha (hau.of_dvd_right (dvd_mul_left _ _)),
    agree_on_units h b hb (hc.of_dvd_right (dvd_mul_left _ _)),← map_div]
  exact hq

theorem local_discrepancies (h : ¬LocalCharacter χ) (hl : LocalCharacter ψ) :
    ManyDiscrepancies (primeValues (χ / ψ)) := by
  intro R
  by_contra! hn
  apply h
  apply hl.change_primes (R := R)
  intro p hp hr
  exact div_eq_one.mp (hn p hp hr)

end Pythagorean.Spectrum
