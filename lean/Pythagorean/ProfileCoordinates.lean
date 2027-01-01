import Pythagorean.ProfileAgreement
import Pythagorean.LocalArithmetic

/-!
# Clean representatives of single-prime coordinates
-/

noncomputable section

namespace Pythagorean.Profiles

open Finset Sieve Residues Concentration
open scoped Classical

variable {s : Finset ℕ} {q b H p m n : ℕ} {B : Set ℕ}

theorem dvd_period (hq : 0 < q) (hb : q ≤ b) (hh : q ≤ H) :
    q ∣ period (primes b) H := by
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p k hp hk
  by_cases hz : k = 0
  · simp [hz]
  have hp' := Nat.le_of_dvd hq ((dvd_pow_self p hz).trans hk)
  have hk' := (hp.pow_dvd_iff_le_factorization hq.ne').mp hk
  have ht : k ≤ H := hk'.trans ((Nat.factorization_lt _ hq.ne').le.trans hh)
  have hd : p^H ∣ period (primes b) H :=
    dvd_prod_of_mem _ (mem_primes.mpr ⟨hp,hp'.trans hb⟩)
  exact (pow_dvd_pow _ ht).trans hd

theorem agree_period (hs : ∀ p ∈ s, Nat.Prime p) (h : ∀ p ∈ s, m ≡ n [MOD p^H]) :
    m ≡ n [MOD period s H] := by
  induction s using Finset.induction_on with
  | empty => rw [period,prod_empty]; exact Nat.modEq_one
  | @insert p s hp ih =>
    have hr := fun q hq => hs q (mem_insert_of_mem hq)
    have hc := period_coprime (hs _ (mem_insert_self _ _)) hr hp H H
    rw [period,prod_insert hp]
    exact (Nat.modEq_and_modEq_iff_modEq_mul hc).mp
      ⟨h p (mem_insert_self _ _),ih hr (fun q hq => h q (mem_insert_of_mem hq))⟩

def Coordinate (s : Finset ℕ) (H p : ℕ) (a : (ZMod (p^H))ˣ) (n : ℕ) :=
  (n:ZMod (p^H)) = a ∧ n ≡ 1 [MOD period (s.erase p) H]

theorem coordinate_exists (hs : ∀ r ∈ s, Nat.Prime r) (hp : p ∈ s) (hB : Sparse B)
    (a : (ZMod (p^H))ˣ) : ∃ n, Clean B n ∧ Coordinate s H p a n := by
  let M := p^H
  let R := period (s.erase p) H
  have hm : 0 < M := pow_pos (hs p hp).pos _
  letI : NeZero (p^H) := ⟨hm.ne'⟩
  have hr (r) (h : r ∈ s.erase p) : Nat.Prime r := hs _ (mem_erase.mp h).2
  have hc : M.Coprime R := period_coprime (hs p hp) hr (notMem_erase _ _) H H
  let x := Nat.chineseRemainder hc (a:ZMod (p^H)).val 1
  have h₁ : x.val.Coprime M := by
    rw [Nat.coprime_iff_gcd_eq_one,x.property.1.gcd_eq]
    exact ZMod.val_coe_unit_coprime a
  have h₂ : x.val.Coprime R := by
    rw [Nat.coprime_iff_gcd_eq_one,x.property.2.gcd_eq,Nat.gcd_one_left]
  have hp' : 0 < M*R := mul_pos hm (period_pos hr H)
  obtain ⟨n,hn,_,he,ha⟩ := Signal.representative hp'
    (ZMod.unitOfCoprime x.val (Nat.coprime_mul_iff_left.mpr ⟨h₁.symm,h₂.symm⟩).symm) hB
  rw [ZMod.coe_unitOfCoprime,ZMod.natCast_eq_natCast_iff] at he
  have hx := (Nat.modEq_and_modEq_iff_modEq_mul hc).mpr he
  refine ⟨n,⟨hn,ha⟩,?_,hx.2.trans x.property.2⟩
  exact ((ZMod.natCast_eq_natCast_iff _ _ _).mpr (hx.1.trans x.property.1)).trans
    (ZMod.natCast_zmod_val _)

variable {x y : (ZMod (p^H))ˣ}

theorem Coordinate.at_other (h : Coordinate s H p x n) (hq : q ∈ s) (he : q ≠ p) :
    (n:ZMod (q^H)) = 1 := by
  have hd : q^H ∣ period (s.erase p) H := dvd_prod_of_mem _ (mem_erase.mpr ⟨he,hq⟩)
  simpa only [Nat.cast_one] using (ZMod.natCast_eq_natCast_iff _ _ _).mpr (h.2.of_dvd hd)

theorem Coordinate.mul (hm : Coordinate s H p x m) (hn : Coordinate s H p y n) :
    Coordinate s H p (x*y) (m*n) := by
  exact ⟨by rw [Nat.cast_mul,hm.1,hn.1,Units.val_mul],by simpa using hm.2.mul hn.2⟩

end Pythagorean.Profiles

