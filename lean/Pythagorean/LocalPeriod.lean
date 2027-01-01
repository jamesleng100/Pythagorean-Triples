import Pythagorean.Valuation
import Pythagorean.RationalLift

/-!
# Truncation of prime-power factors with a common valuation cutoff
-/

noncomputable section

namespace Pythagorean.Residues

open Finset

variable {s t : Finset ℕ} {p H K n : ℕ} {G : Type} [CommGroup G]

def period (s : Finset ℕ) (H : ℕ) := ∏ p ∈ s, p^H

theorem period_pos (hs : ∀ p ∈ s, Nat.Prime p) (H : ℕ) : 0 < period s H :=
  prod_pos (fun p hp => pow_pos (hs p hp).pos _)

theorem period_coprime (hp : p.Prime) (hs : ∀ q ∈ s, Nat.Prime q) (hx : p ∉ s)
    (K H : ℕ) : (p^K).Coprime (period s H) := by
  rw [period,Nat.coprime_prod_right_iff]
  exact fun q hq => Nat.coprime_pow_primes K H hp (hs _ hq) (fun he => hx (he.symm ▸ hq))

theorem period_pair (hs : ∀ p ∈ s, Nat.Prime p) (ht : ∀ q ∈ t, Nat.Prime q)
    (hd : Disjoint s t) (K H : ℕ) : (period s K).Coprime (period t H) := by
  rw [period,Nat.coprime_prod_left_iff]
  exact fun p hp => period_coprime (hs _ hp) ht (Finset.disjoint_left.mp hd hp) _ _

def piece (U : D →* G) (s : Finset ℕ) (n : ℕ) :=
  ∏ p ∈ s, U (posNat p) ^ n.factorization p

def entry (U : D →* G) (p H : ℕ) (a : ZMod (p^H)) :=
  U (posNat p) ^ a.val.factorization p

def tableAt (U : D →* G) (s : Finset ℕ) (H M : ℕ) (a : ZMod M) :=
  ∏ p ∈ s, entry U p H a.val

abbrev table (U : D →* G) (s : Finset ℕ) (H : ℕ) := tableAt U s H (period s H)

theorem table_nat (U : D →* G) (s : Finset ℕ) (H n : ℕ) :
    table U s H n = ∏ p ∈ s, entry U p H n := by
  unfold table tableAt
  refine prod_congr rfl fun p hp => ?_
  have hd : p^H ∣ period s H := dvd_prod_of_mem _ hp
  rw [ZMod.val_natCast,(ZMod.natCast_eq_natCast_iff' _ n (p^H)).mpr (Nat.mod_mod_of_dvd n hd)]

theorem valuation_mod (hp : p.Prime) (hn : 0 < n) (hh : ¬ p^H ∣ n) :
    (n:ZMod (p^H)).val.factorization p = n.factorization p := by
  letI : NeZero (p^H) := ⟨(pow_pos hp.pos H).ne'⟩
  have he : (n:ZMod (p^H)).val ≡ n [MOD p^H] :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mp (ZMod.natCast_zmod_val _)
  have hz : 0 < (n:ZMod (p^H)).val :=
    Nat.pos_of_ne_zero fun h => hh ((he.dvd_iff (dvd_refl _)).mp (by rw [h]; exact dvd_zero _))
  have hl : n.factorization p < H :=
    lt_of_not_ge (fun h => hh ((hp.pow_dvd_iff_le_factorization hn.ne').mpr h))
  refine Sieve.ord_of_dvd hp hz ((he.dvd_iff (pow_dvd_pow _ hl.le)).mpr ?_) ?_
  · exact (hp.pow_dvd_iff_le_factorization hn.ne').mpr le_rfl
  rw [he.dvd_iff (pow_dvd_pow _ hl),hp.pow_dvd_iff_le_factorization hn.ne']
  omega

theorem table_eq (U : D →* G) (hs : ∀ p ∈ s, Nat.Prime p)
    (hn : 0 < n) (hh : ∀ p ∈ s, ¬ p^H ∣ n) : table U s H n = piece U s n := by
  rw [table_nat,piece]
  refine prod_congr rfl fun p hp => ?_
  rw [entry,valuation_mod (hs p hp) hn (hh p hp)]

end Pythagorean.Residues

