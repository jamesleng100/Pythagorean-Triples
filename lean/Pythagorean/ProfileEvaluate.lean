import Pythagorean.ProfileChart

/-!
# Evaluation of every predictable character on a clean integer
-/

noncomputable section

namespace Pythagorean.Profiles

open Finset Residues
open scoped Classical

variable {F : Type} [CommGroup F] {A : D →* F}
    {H p m n : ℕ} {s : Finset ℕ} {B : Set ℕ} {ξ : F →* Circle}

def resUnit (M n : ℕ) : (ZMod M)ˣ :=
  if h : n.Coprime M then ZMod.unitOfCoprime _ h else 1

theorem resUnit_val (h : n.Coprime m) : (resUnit m n : ZMod m) = n := by
  rw [resUnit,dif_pos h,ZMod.coe_unitOfCoprime]

theorem pos_prod {I : Type} (s : Finset I) (f : I → ℕ) (h : ∀ i ∈ s, 0 < f i) :
    posNat (∏ i ∈ s, f i) = ∏ i ∈ s, posNat (f i) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [prod_empty,prod_empty]
    exact Subtype.ext ((posNat_val Nat.zero_lt_one).trans Nat.cast_one)
  | @insert i s hi ih =>
    have ht := fun j hj => h j (mem_insert_of_mem hj)
    rw [prod_insert hi,prod_insert hi,posNat_mul (h i (mem_insert_self _ _)) (prod_pos ht),ih ht]

namespace Chart

variable (C : Chart A s H B)

theorem evaluate (hξ : Predictable A ξ) (hn : Clean B n)
    (hc : ∀ p ∈ s, n.Coprime (p^H)) :
    ξ (A (posNat n)) = ∏ p ∈ s, ξ (C.value p (resUnit (p^H) n)) := by
  let g := fun p => C.rep p (resUnit (p^H) n)
  have hv (p) (hp : p ∈ s) : Clean B (g p) ∧ Coordinate s H p (resUnit (p^H) n) (g p) :=
    C.valid p hp _
  have hh (p) (hp : p ∈ s) : (∏ q ∈ s, g q) ≡ n [MOD p^H] := by
    rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_prod,prod_eq_single_of_mem p hp]
    · rw [(hv p hp).2.1,resUnit_val (hc p hp)]
    intro q hq h
    exact (hv q hq).2.at_other hp h.symm
  have ht := C.agree ξ hξ _ _ (Clean.prod fun p hp => (hv p hp).1) hn (agree_period C.prime hh)
  rw [← ht,pos_prod _ _ (fun p hp => (hv p hp).1.1),map_prod,map_prod]
  rfl

theorem evaluate_prime (hξ : Predictable A ξ) (hs : ∀ r ∈ s, r ∈ B) (hp : p.Prime)
    (hb : p ∉ B) :
    ξ (A (posNat p)) = ∏ r ∈ s, ξ (C.value r (resUnit (r^H) p)) := by
  refine C.evaluate hξ ⟨hp.pos,fun q hq hd => ?_⟩ (fun r hr => ?_)
  · rwa [(Nat.prime_dvd_prime_iff_eq hq hp).mp hd]
  exact (hp.coprime_iff_not_dvd.mpr fun h => hb
    (((Nat.prime_dvd_prime_iff_eq hp (C.prime r hr)).mp h).symm ▸ hs r hr)).pow_right H

end Chart

end Pythagorean.Profiles

