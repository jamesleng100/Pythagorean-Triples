import Pythagorean.UnitSections
import Pythagorean.ProfileCorrection

/-!
# Bounded unit representatives and a single variable exponent

All local values are chosen in the finite group. Their required
identities need only hold when tested by predictable restrictions.
-/

noncomputable section

namespace Pythagorean.Profiles.Chart

open Finset Residues
open scoped Classical

variable {F : Type} [CommGroup F] {A : D →* F} {ℓ H p n : ℕ} {s t : Finset ℕ}
    {B : Set ℕ} {ξ : F →* Circle} (C : Chart A s H B)

def base (p n : ℕ) := C.value p (sectionAt p H (localUnit p 2 n))

def mark (hl : ℓ.Prime) := C.value ℓ (generator hl H)

theorem power_component (hF : ∀ x : F, ∃ a : ℕ, x^(ℓ^a) = 1)
    (hξ : Predictable A ξ) (hp : p ∈ s) (x : (ZMod (p^H))ˣ) :
    ∃ a : ℕ, C.component hξ hp x ^ (ℓ^a) = 1 := by
  obtain ⟨a,ha⟩ := hF (C.value p x)
  refine ⟨a,?_⟩
  change ξ (C.value p x) ^ (ℓ^a) = 1
  rw [← map_pow,ha,map_one]

theorem off_generator (hl : ℓ.Prime) (hh : 2 ≤ H)
    (hF : ∀ x : F, ∃ a : ℕ, x^(ℓ^a) = 1)
    (hξ : Predictable A ξ) (hp : p ∈ s) (hne : p ≠ ℓ) :
    ξ (C.mark (C.prime p hp)) = 1 :=
  generator_trivial (C.prime p hp) hl hne hh _ (C.power_component hF hξ hp)

theorem base_split (hh : 2 ≤ H) (hξ : Predictable A ξ) (hp : p ∈ s) (hn : 0 < n) :
    ξ (C.value p (localUnit p H n)) =
      ξ (C.base p n) * ξ (C.mark (C.prime p hp)) ^ clock p H n := by
  rw [section_product (C.prime p hp) hh hn,C.value_mul hξ hp,C.value_pow hξ hp]
  rfl

theorem unitProduct_low (hl : ℓ.Prime) (hh : 2 ≤ H)
    (hF : ∀ x : F, ∃ a : ℕ, x^(ℓ^a) = 1)
    (hξ : Predictable A ξ) (ht : t ⊆ s) (hl' : ℓ ∈ t) (hn : 0 < n) :
    ξ (C.unitProduct t n) = ξ (∏ p ∈ t, C.base p n) * ξ (C.mark hl)^clock ℓ H n := by
  rw [unitProduct,map_prod,map_prod]
  have he (p) (hp : p ∈ t) :
      ξ (C.value p (localUnit p H n)) =
        ξ (C.base p n) * (if p = ℓ then ξ (C.mark hl)^clock ℓ H n else 1) := by
    rw [C.base_split hh hξ (ht hp) hn]
    by_cases h : p = ℓ
    · subst p
      rw [if_pos rfl]
    rw [if_neg h,C.off_generator hl hh hF hξ (ht hp) h,one_pow]
  rw [prod_congr rfl he,prod_mul_distrib,prod_ite_eq',if_pos hl']

end Pythagorean.Profiles.Chart

