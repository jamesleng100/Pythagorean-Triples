import Pythagorean.SparsePrimes
import Pythagorean.LowBlock
import Pythagorean.SignalUnits

/-!
# Units represented by products of primes outside a sparse set

Use the second coordinate of a sieve grid. Its first Pythagorean entry
is divisible by every prime dividing that coordinate.
-/

noncomputable section

namespace Pythagorean.Signal

open Sieve Concentration Filter
open scoped Classical

variable {Q : ℕ} {B : Set ℕ}

theorem representative (hQ : 0 < Q) (u : (ZMod Q)ˣ) (hb : Sparse B) :
    ∃ n : ℕ, 0 < n ∧ n.Coprime Q ∧ (n:ZMod Q) = u ∧
      ∀ p : ℕ, p.Prime → p ∣ n → p ∉ B := by
  obtain ⟨b,hh⟩ := sparse_grid hb (by norm_num : (0:ℝ) < 1/2)
  let s := levels Q 0 b
  have hm := s.divides_modulus hQ (by simp [s,levels])
  letI : NeZero (modulus s.Y) := ⟨(modulus_pos _).ne'⟩
  obtain ⟨v,hv⟩ := ZMod.unitsMap_surjective hm u
  let a := (v:ZMod (modulus s.Y)).val
  let g : Grid := ⟨modulus s.Y,a,ZMod.val_lt _,0,0,le_rfl⟩
  have h₁ : (a:ZMod Q) = u := by
    rw [← hv,ZMod.unitsMap_val]
    exact (ZMod.cast_natCast hm a).symm.trans
      (congrArg (fun x : ZMod (modulus s.Y) => (x.cast:ZMod Q)) (ZMod.natCast_zmod_val _))
  have ha : a.Coprime g.Q := ZMod.val_coe_unit_coprime v
  obtain ⟨N,hN⟩ := (hh _ (by simp [s,levels] : b ≤ s.Y) g rfl).exists
  have hx : ∃ x : Grid.Square N, ¬ exceptional B s.Y (g.shape x) := by
    by_contra! he
    simp only [flag,if_pos (he _),avg_const] at hN
    norm_num at hN
  obtain ⟨x,hx⟩ := hx
  let n := (g.shape x).n
  have he : n ≡ a [MOD g.Q] := g.second_residue x
  have hc : n.Coprime g.Q := by rw [Nat.coprime_iff_gcd_eq_one,he.gcd_eq]; exact ha
  refine ⟨n,(g.shape x).hn,hc.of_dvd_right hm,
    ((ZMod.natCast_eq_natCast_iff _ _ _).mpr (he.of_dvd hm)).trans h₁,?_⟩
  intro p hp hd ht
  have hy : s.Y < p := by
    by_contra! hle
    have hp' : p ∣ g.Q := (dvd_pow_self p
      (show 4*s.Y ≠ 0 from by have := s.low; have := s.mid; have := s.high; omega)).trans
        (low_modulus (place hp hle))
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,hd,hp'⟩) hc
  exact hx ⟨p,hp,ht,hy,Or.inl (hd.trans (dvd_mul_left n _))⟩

theorem from_prime_values {G : Type} [CommGroup G] (f : D →* G) {n : ℕ} (hn : 0 < n)
    (hs : ∀ p : ℕ, p.Prime → p ∣ n → f (posNat p) = 1) : f (posNat n) = 1 := by
  have he (l : List ℕ) (hl : 0 < l.prod) (hp : ∀ p ∈ l, f (posNat p) = 1) :
      f (posNat l.prod) = 1 := by
    induction l with
    | nil =>
      have h : posNat 1 = 1 := by
        apply Subtype.ext
        rw [posNat_val Nat.zero_lt_one]
        exact Nat.cast_one
      simp [h]
    | cons p l ih =>
      rw [List.prod_cons] at hl
      have h₁ : 0 < p := Nat.pos_of_ne_zero fun h => by simp [h] at hl
      have h₂ : 0 < l.prod := Nat.pos_of_ne_zero fun h => by simp [h] at hl
      rw [List.prod_cons,posNat_mul h₁ h₂,map_mul,hp p (by simp),
        ih h₂ (fun q h => hp _ (by simp [h])),one_mul]
  have hh := he n.primeFactorsList (by rwa [Nat.prod_primeFactorsList hn.ne'])
    (fun p h => hs p (Nat.prime_of_mem_primeFactorsList h) (Nat.dvd_of_mem_primeFactorsList h))
  rwa [Nat.prod_primeFactorsList hn.ne'] at hh

theorem UnitLift.unique {j : D →* (ZMod Q)ˣ} (hj : UnitLift j) (hQ : 0 < Q)
    (ξ : (ZMod Q)ˣ →* Circle) (hb : Sparse B)
    (he : ∀ p : ℕ, p.Prime → p ∉ B → ξ (j (posNat p)) = 1) : ξ = 1 := by
  refine MonoidHom.ext fun u => ?_
  obtain ⟨n,hn,hc,hu,hh⟩ := representative hQ u hb
  have hx : j (posNat n) = u := Units.ext ((hj n hn hc).trans hu)
  rw [← hx]
  exact from_prime_values (ξ.comp j) hn (fun p hp hd => he p hp (hh p hp hd))

end Pythagorean.Signal

