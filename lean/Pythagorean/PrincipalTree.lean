import Mathlib

/-!
# Successive constraints on abelian groups

The levels are indexed by natural numbers. A finite experiment uses
an initial segment of these levels. On one cell of the preceding
level the next test is a coset, possibly empty.
-/

noncomputable section

namespace Pythagorean.Principal

variable {I G : Type} [CommGroup G] {H K : Subgroup G} {a b c : G}

def Same (H : Subgroup G) (a b : G) := a / b ∈ H

theorem Same.refl (H : Subgroup G) (a : G) : Same H a a := by
  rw [Same,div_self']
  exact H.one_mem

theorem Same.symm (h : Same H a b) : Same H b a := by
  unfold Same at *
  rw [← inv_div]
  exact H.inv_mem h

theorem Same.trans (h : Same H a b) (h' : Same H b c) : Same H a c := by
  unfold Same at *
  rw [← div_mul_div_cancel a b c]
  exact H.mul_mem h h'

theorem Same.mono (h : Same H a b) (hl : H ≤ K) : Same K a b := hl h

theorem Same.translate (H : Subgroup G) (t a b : G) :
    Same H (t*a) (t*b) ↔ Same H a b := by
  rw [Same,Same,mul_div_mul_left_eq_div]

def Cosetal (A : Set G) := ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x / y * z ∈ A

structure Tree (I G : Type) [CommGroup G] where
  prefixAt : ℕ → I → Subgroup G
  pass : ℕ → Set (I → G)
  start : ∀ i, prefixAt 0 i = ⊤
  smaller : ∀ i, Antitone (fun k => prefixAt k i)
  down : Antitone pass
  stable : ∀ k x y, x ∈ pass k → (∀ i, Same (prefixAt k i) (x i) (y i)) → y ∈ pass k
  forced : ∀ k x y, x ∈ pass k → y ∈ pass k → ∀ i,
    (∀ j, j ≠ i → Same (prefixAt k j) (x j) (y j)) → Same (prefixAt k i) (x i) (y i)
  affine : ∀ k x y z, x ∈ pass (k+1) → y ∈ pass (k+1) → z ∈ pass (k+1) →
    (∀ i, Same (prefixAt k i) (x i) (y i)) →
    (∀ i, Same (prefixAt k i) (z i) (y i)) → x / y * z ∈ pass (k+1)

namespace Tree

variable (T : Tree I G) {k l : ℕ} {x y : I → G}

def agrees (k : ℕ) (x y : I → G) := ∀ i, Same (T.prefixAt k i) (x i) (y i)

theorem back (h : k ≤ l) (he : T.agrees l x y) : T.agrees k x y :=
  fun i => (he i).mono (T.smaller i h)

theorem affine_cell (k : ℕ) (u : I → G) :
    Cosetal {x | x ∈ T.pass (k+1) ∧ T.agrees k x u} := by
  rintro x ⟨hx,hxu⟩ y ⟨hy,hyu⟩ z ⟨hz,hzu⟩
  have hxy : T.agrees k x y := fun i => (hxu i).trans (hyu i).symm
  refine ⟨T.affine k x y z hx hy hz hxy (fun i => (hzu i).trans (hyu i).symm),?_⟩
  intro i
  change (x i / y i * z i) / u i ∈ T.prefixAt k i
  rw [mul_div_assoc]
  exact (T.prefixAt k i).mul_mem (hxy i) (hzu i)

end Tree

end Pythagorean.Principal

