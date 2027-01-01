import Pythagorean.ProfileCoordinates

/-!
# Simultaneous lifts on the local unit factors of a common modulus

No group law is required of the lifts. Each predictable restriction sees
a genuine homomorphism.
-/

noncomputable section

namespace Pythagorean.Profiles

open Finset Residues Concentration
open scoped Classical

variable {F : Type} [CommGroup F] {A : D →* F}
    {H p m n : ℕ} {s : Finset ℕ} {B : Set ℕ} {ξ : F →* Circle}

structure Chart (A : D →* F) (s : Finset ℕ) (H : ℕ) (B : Set ℕ) where
  prime : ∀ r ∈ s, Nat.Prime r
  agree : Agreement A (period s H) B
  rep : ∀ r, (ZMod (r^H))ˣ → ℕ
  valid : ∀ r ∈ s, ∀ x, Clean B (rep r x) ∧ Coordinate s H r x (rep r x)

theorem chart_exists (hs : ∀ r ∈ s, Nat.Prime r) (hb : Sparse B)
    (ha : Agreement A (period s H) B) : Nonempty (Chart A s H B) := by
  have hh (r : ℕ) (x : (ZMod (r^H))ˣ) :
      ∃ n, r ∈ s → Clean B n ∧ Coordinate s H r x n := by
    by_cases hr : r ∈ s
    · obtain ⟨n,hn⟩ := coordinate_exists hs hr hb x
      exact ⟨n,fun _ => hn⟩
    exact ⟨1,fun h => (hr h).elim⟩
  choose g hg using hh
  exact ⟨⟨hs,ha,g,fun r hr x => hg r x hr⟩⟩

namespace Chart

variable (C : Chart A s H B)

def value (p : ℕ) (x : (ZMod (p^H))ˣ) := A (posNat (C.rep p x))

theorem unique (hξ : Predictable A ξ) (hp : p ∈ s) (x : (ZMod (p^H))ˣ)
    (hn : Clean B n) (hx : Coordinate s H p x n) :
    ξ (C.value p x) = ξ (A (posNat n)) := by
  obtain ⟨h₁,h₂⟩ := C.valid p hp x
  refine C.agree ξ hξ _ _ h₁ hn (agree_period C.prime fun q hq => ?_)
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  by_cases he : q = p
  · subst q
    exact h₂.1.trans hx.1.symm
  rw [h₂.at_other hq he,hx.at_other hq he]

theorem value_mul (hξ : Predictable A ξ) (hp : p ∈ s) (x y : (ZMod (p^H))ˣ) :
    ξ (C.value p (x*y)) = ξ (C.value p x) * ξ (C.value p y) := by
  obtain ⟨hx,hu⟩ := C.valid p hp x
  obtain ⟨hy,hv⟩ := C.valid p hp y
  rw [C.unique hξ hp (x*y) (hx.mul hy) (hu.mul hv),posNat_mul hx.1 hy.1,map_mul,map_mul]
  rfl

theorem value_one (hξ : Predictable A ξ) (hp : p ∈ s) : ξ (C.value p 1) = 1 := by
  apply mul_left_cancel (a := ξ (C.value p 1))
  rw [← C.value_mul hξ hp,one_mul,mul_one]

def component (hξ : Predictable A ξ) (hp : p ∈ s) : (ZMod (p^H))ˣ →* Circle where
  toFun x := ξ (C.value p x)
  map_one' := C.value_one hξ hp
  map_mul' := C.value_mul hξ hp

theorem value_pow (hξ : Predictable A ξ) (hp : p ∈ s) (x : (ZMod (p^H))ˣ) (k : ℕ) :
    ξ (C.value p (x^k)) = ξ (C.value p x)^k := map_pow (C.component hξ hp) x k

end Chart

end Pythagorean.Profiles

