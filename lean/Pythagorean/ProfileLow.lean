import Pythagorean.ProfileBase

/-!
# The bounded bases of the low period
-/

noncomputable section

namespace Pythagorean.Profiles.Chart

open Finset Residues
open scoped Classical

variable {F G : Type} [CommGroup F] [CommGroup G] {A : D →* F}
    {ℓ H J n : ℕ} {s t : Finset ℕ} {B : Set ℕ} (C : Chart A s H B)
    (f : F →* G) (W : D →* G)

def baseTable (t : Finset ℕ) (J : ℕ) (r : ZMod (period t (J+2))) :=
  piece W t r.val * f (∏ p ∈ t, C.base p r.val)

def low (hl : ℓ.Prime) (t : Finset ℕ) (J : ℕ) (r : ZMod (period t (J+H))) :=
  C.baseTable f W t J r.val * f (C.mark hl) ^ clock ℓ H r.val

theorem baseTable_nat (ht : t ⊆ s) (hn : 0 < n)
    (h : ∀ p ∈ t, ¬p^J ∣ n) :
    C.baseTable f W t J n = piece W t n * f (∏ p ∈ t, C.base p n) := by
  letI : NeZero (period t (J+2)) := ⟨(period_pos (fun p hp => C.prime p (ht hp)) _).ne'⟩
  have he (p) (hp : p ∈ t) :
      (n : ZMod (period t (J+2))).val ≡ n [MOD p^(J+2)] :=
    sample_agrees (p := p) (Q := period t (J+2)) (H := J+2) (dvd_prod_of_mem _ hp) n
  unfold baseTable piece
  refine congrArg₂ (· * ·) (prod_congr rfl fun p hp => ?_)
    (congrArg f (prod_congr rfl fun p hp => ?_))
  · have hv := (val_agrees (C.prime p (ht hp)) hn (h p hp)
      ((he p hp).of_dvd (pow_dvd_pow p (Nat.le_add_right J 2)))).2
    rw [hv]
  rw [base,base,localUnit_agrees (C.prime p (ht hp)) hn (h p hp) (he p hp)]

theorem low_nat (hl : ℓ.Prime) (hh : 2 ≤ H)
    (hF : ∀ x : F, ∃ a : ℕ, x^(ℓ^a) = 1) {ψ : G →* Circle}
    (hξ : Predictable A (ψ.comp f)) (ht : t ⊆ s) (hl' : ℓ ∈ t)
    (hn : 0 < n) (h : ∀ p ∈ t, ¬p^J ∣ n) :
    ψ (C.low f W hl t J n) = ψ (piece W t n * f (C.unitProduct t n)) := by
  letI : NeZero (period t (J+H)) := ⟨(period_pos (fun p hp => C.prime p (ht hp)) _).ne'⟩
  have hd : period t (J+2) ∣ period t (J+H) :=
    Finset.prod_dvd_prod_of_dvd _ _ fun p _ => pow_dvd_pow p (Nat.add_le_add_left hh _)
  have he : ((n : ZMod (period t (J+H))).val : ZMod (period t (J+2))) = n := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mpr
    have hq : (n : ZMod (period t (J+H))).val ≡ n [MOD period t (J+H)] :=
      (ZMod.natCast_eq_natCast_iff _ _ _).mp (ZMod.natCast_zmod_val _)
    exact hq.of_dvd hd
  have hc := localUnit_agrees hl hn (h ℓ hl')
    (sample_agrees (p := ℓ) (Q := period t (J+H)) (H := J+H) (dvd_prod_of_mem _ hl') n)
  have hu := C.unitProduct_low hl hh hF hξ ht hl' hn
  simp only [MonoidHom.comp_apply] at hu
  rw [low,he,C.baseTable_nat f W ht hn h,clock,hc,map_mul,map_mul,map_pow,
    map_mul ψ (piece W t n) (f (C.unitProduct t n)),hu,mul_assoc]
  rfl

end Pythagorean.Profiles.Chart

