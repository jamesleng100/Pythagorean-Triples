import Pythagorean.Pretence
import Pythagorean.RationalLift

/-!
# Extending the reduction map on the units to the positive rationals

The values chosen at the primes of the modulus play no role.
-/

noncomputable section

namespace Pythagorean.Signal

open Spectrum Sieve

variable {Q : ℕ}

def UnitLift (j : D →* (ZMod Q)ˣ) :=
  ∀ n : ℕ, 0 < n → n.Coprime Q → (j (posNat n):ZMod Q) = n

theorem exists_unit_lift (Q : ℕ) : ∃ j : D →* (ZMod Q)ˣ, UnitLift j := by
  let k := fun p : ℕ => if hp : p.Coprime Q then ZMod.unitOfCoprime p hp else 1
  let a := fun n : ℕ => (n.primeFactorsList.map k).prod
  have hm (m n : ℕ) (h₁ : 0 < m) (h₂ : 0 < n) : a (m*n) = a m * a n := by
    have h := ((Nat.perm_primeFactorsList_mul h₁.ne' h₂.ne').map k).prod_eq
    simpa only [List.map_append,List.prod_append] using h
  obtain ⟨j,hj⟩ := extend_multiplicative a hm
  refine ⟨j,?_⟩
  intro n hn hc
  have h₁ : posNat 1 = 1 := by
    apply Subtype.ext
    rw [posNat_val Nat.zero_lt_one]
    exact Nat.cast_one
  have he := hj n 1 hn Nat.zero_lt_one
  rw [h₁,div_one,show a 1 = 1 by simp [a],div_one] at he
  have hl (l : List ℕ) (hs : ∀ p ∈ l, p.Coprime Q) :
      ((l.map k).prod:ZMod Q) = l.prod := by
    induction l with
    | nil => simp
    | cons p l ih =>
      rw [List.map_cons,List.prod_cons,Units.val_mul,ih (fun q hq => hs q (by simp [hq])),
        List.prod_cons,Nat.cast_mul]
      unfold k
      rw [dif_pos (hs p (by simp)),ZMod.coe_unitOfCoprime]
  rw [he]
  have ht := hl n.primeFactorsList (fun _ hp =>
    hc.of_dvd_left (Nat.dvd_of_mem_primeFactorsList hp))
  rwa [Nat.prod_primeFactorsList hn.ne'] at ht

namespace UnitLift

variable {j : D →* (ZMod Q)ˣ} (hj : UnitLift j) (hQ : 0 < Q) (ξ : (ZMod Q)ˣ →* Circle)
    {χ ψ : D →* Circle}

include hj hQ

theorem local_div (hl : LocalCharacter ψ) : LocalCharacter (ψ / ξ.comp j) := by
  intro ε he
  obtain ⟨d,e,hd,hh⟩ := hl ε he
  refine ⟨d*Q,e,mul_pos hd hQ,?_⟩
  rintro a b ⟨ha,hb,hc,hm,h₁,h₂⟩
  have hbc := hc.of_dvd_right (dvd_mul_left Q d)
  have heq := hm.of_dvd (dvd_mul_left Q d)
  have hac : a.Coprime Q := by rw [Nat.coprime_iff_gcd_eq_one,heq.gcd_eq]; exact hbc
  have hu : j (posNat a) = j (posNat b) := Units.ext (by
    rw [hj _ ha hac,hj _ hb hbc,ZMod.natCast_eq_natCast_iff]; exact heq)
  rw [MonoidHom.div_apply,MonoidHom.comp_apply,map_div j,hu,div_self',map_one,div_one]
  exact hh _ _ ⟨ha,hb,hc.of_dvd_right (dvd_mul_right d Q),hm.of_dvd (dvd_mul_right d Q),h₁,h₂⟩

theorem untwist (h : Pretends (χ * ξ.comp j)) : Pretends χ := by
  obtain ⟨ψ,hψ,hp⟩ := h
  refine ⟨_,hj.local_div hQ ξ hψ,?_⟩
  rw [div_div_eq_mul_div]
  exact hp

end UnitLift

end Pythagorean.Signal

