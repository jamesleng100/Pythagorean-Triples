import Pythagorean.ProfileStrip

/-!
# Correcting the prime values by the simultaneous lifts
-/

noncomputable section

namespace Pythagorean.Profiles.Chart

open Finset Residues
open scoped Classical

variable {F G : Type} [CommGroup F] [CommGroup G] {A : D →* F}
    {H p m n : ℕ} {s t : Finset ℕ} {B : Set ℕ} {ξ : F →* Circle}
    (C : Chart A s H B)

def unitProduct (t : Finset ℕ) (n : ℕ) :=
  ∏ p ∈ t, C.value p (localUnit p H n)

theorem unitProduct_mul (hξ : Predictable A ξ) (ht : t ⊆ s) (hm : 0 < m) (hn : 0 < n) :
    ξ (C.unitProduct t (m*n)) = ξ (C.unitProduct t m) * ξ (C.unitProduct t n) := by
  simp only [unitProduct,map_prod,← prod_mul_distrib]
  refine prod_congr rfl fun p hp => ?_
  rw [localUnit_mul (C.prime p (ht hp)) hm hn,C.value_mul hξ (ht hp)]

def Correct (f : F →* G) (U W : D →* G) :=
  ∀ p : ℕ, p.Prime → W (posNat p) = U (posNat p) / f (C.unitProduct s p)

theorem correct_exists (f : F →* G) (U : D →* G) : ∃ W, C.Correct f U W :=
  prime_hom fun p => U (posNat p) / f (C.unitProduct s p)

variable {f : F →* G} {U W : D →* G} {ψ : G →* Circle}

theorem correct_nat (hw : C.Correct f U W) (hξ : Predictable A (ψ.comp f)) (hn : 0 < n) :
    ψ (U (posNat n)) = ψ (W (posNat n)) * ψ (f (C.unitProduct s n)) := by
  obtain ⟨j,hj⟩ := extend_nat (fun n => (ψ.comp f) (C.unitProduct s n))
    (fun _ _ hm hn => C.unitProduct_mul hξ (Finset.Subset.refl _) hm hn)
  have hd := Signal.from_prime_values (((ψ.comp U)/(ψ.comp W))/j) hn (by
    intro p hp _
    rw [MonoidHom.div_apply,MonoidHom.div_apply,MonoidHom.comp_apply,
      MonoidHom.comp_apply,hw _ hp,hj _ hp.pos,MonoidHom.comp_apply,map_div,
      div_eq_one,div_eq_iff_eq_mul,mul_comm,div_mul_cancel])
  rw [MonoidHom.div_apply,MonoidHom.div_apply,MonoidHom.comp_apply,
    MonoidHom.comp_apply,hj _ hn,MonoidHom.comp_apply,div_eq_one,div_eq_iff_eq_mul] at hd
  exact hd.trans (mul_comm _ _)

theorem correct_prime (hw : C.Correct f U W) (hξ : Predictable A (ψ.comp f))
    (hs : ∀ r ∈ s, r ∈ B) (hp : p.Prime) (hb : p ∉ B)
    (hu : U (posNat p) = f (A (posNat p))) : ψ (W (posNat p)) = 1 := by
  rw [hw p hp,hu,map_div,div_eq_one]
  change (ψ.comp f) (A (posNat p)) = (ψ.comp f) (C.unitProduct s p)
  rw [C.evaluate_prime hξ hs hp hb,unitProduct,map_prod]
  refine prod_congr rfl fun r hr => ?_
  rw [localUnit,strip_prime hp (show p ≠ r from fun he => hb (he.symm ▸ hs r hr))]

end Pythagorean.Profiles.Chart

