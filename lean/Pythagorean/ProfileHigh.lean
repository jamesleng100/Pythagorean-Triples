import Pythagorean.ProfileCorrection
import Pythagorean.ProfileTruncate
import Pythagorean.LocalLaws

/-!
# Local tables above the uniform cutoff
-/

noncomputable section

namespace Pythagorean.Profiles.Chart

open Finset Residues
open scoped Classical

variable {F G : Type} [CommGroup F] [CommGroup G] {A : D →* F}
    {H K n : ℕ} {s t : Finset ℕ} {B : Set ℕ} (C : Chart A s H B)
    (f : F →* G) (W : D →* G)

def factor (p K : ℕ) (x : ZMod (p^(K+H))) :=
  W (posNat p) ^ x.val.factorization p * f (C.value p (localUnit p H x.val))

def highAt (t : Finset ℕ) (K M : ℕ) (r : ZMod M) :=
  ∏ p ∈ t, C.factor f W p K r.val

abbrev high (t : Finset ℕ) (K : ℕ) := C.highAt f W t K (period t (K+H))

theorem high_cast (t : Finset ℕ) (K n : ℕ) :
    C.high f W t K n = ∏ p ∈ t, C.factor f W p K n := by
  unfold high highAt
  refine prod_congr rfl fun p hp => ?_
  have hd : p^(K+H) ∣ period t (K+H) := dvd_prod_of_mem _ hp
  rw [ZMod.val_natCast,(ZMod.natCast_eq_natCast_iff' _ n (p^(K+H))).mpr (Nat.mod_mod_of_dvd n hd)]

theorem high_nat (ht : t ⊆ s) (hn : 0 < n) (h : ∀ p ∈ t, ¬p^K ∣ n) :
    C.high f W t K n = piece W t n * f (C.unitProduct t n) := by
  rw [C.high_cast,piece,unitProduct,map_prod,← prod_mul_distrib]
  refine prod_congr rfl fun p hp => ?_
  have hpr := C.prime p (ht hp)
  letI : NeZero (p^(K+H)) := ⟨(pow_pos hpr.pos _).ne'⟩
  have he : (n : ZMod (p^(K+H))).val ≡ n [MOD p^(K+H)] := sample_agrees (dvd_refl _) n
  have hv := (val_agrees hpr hn (h p hp)
      (he.of_dvd (pow_dvd_pow p (Nat.le_add_right K H)))).2
  rw [factor,hv,localUnit_agrees hpr hn (h p hp) he]

end Pythagorean.Profiles.Chart

