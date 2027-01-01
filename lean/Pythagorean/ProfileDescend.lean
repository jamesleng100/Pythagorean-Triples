import Pythagorean.ProfileHigh
import Pythagorean.ProfileBase
import Pythagorean.PrimeWaveApprox

/-!
# Reduction of each high factor on the units
-/

noncomputable section

namespace Pythagorean.Profiles.Chart

open Finset Residues PrimeWave
open scoped Classical

variable {F G : Type} [CommGroup F] [CommGroup G] {A : D →* F}
    {ℓ H p K n : ℕ} {s : Finset ℕ} {B : Set ℕ} (C : Chart A s H B)
    {f : F →* G} {W : D →* G} {ψ : G →* Circle}

theorem local_residue (hp : p.Prime) (hh : 0 < H) (h : ¬p ∣ n) :
    (ZMod.unitsMap (dvd_pow_self p hh.ne') (localUnit p H n) : ZMod p) = n := by
  have hn : 0 < n := Nat.pos_of_ne_zero (fun he => h (by rw [he]; exact dvd_zero _))
  rw [ZMod.unitsMap_val,localUnit_val hp hn,ZMod.cast_natCast (dvd_pow_self p hh.ne')]
  simp [strip,Nat.factorization_eq_zero_of_not_dvd h]

theorem factor_on_units [Fact p.Prime] (hl : ℓ.Prime) (hh : 2 ≤ H)
    (hF : ∀ x : F, ∃ a : ℕ, x^(ℓ^a) = 1)
    (hξ : Predictable A (ψ.comp f)) (hp : p ∈ s) (hne : p ≠ ℓ)
    (W : D →* G) (K : ℕ) :
    ∃ χ : (ZMod p)ˣ →* Circle, AgreesOnUnits (scalar (C.factor f W p K) ψ) χ := by
  have hh' : 0 < H := by omega
  obtain ⟨χ,hχ⟩ := unit_descends (C.prime _ hp) hl hne hh' (C.component hξ hp)
    (C.power_component hF hξ hp)
  refine ⟨χ,fun x hx => ?_⟩
  rw [scalar,factor,Nat.factorization_eq_zero_of_not_dvd hx,pow_zero,one_mul,
    ← local_residue (C.prime p hp) hh' hx,lift_apply]
  exact congrArg (fun a : Circle => (a:ℂ)) (hχ (localUnit p H x.val))

end Pythagorean.Profiles.Chart

