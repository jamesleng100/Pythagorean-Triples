import Pythagorean.ProjectiveAction

/-!
# Counting the characters seen by a finite subgroup

No extension theorem for characters is needed. The evaluations on
the image subgroup are distinct characters by nondegeneracy, hence
their number is bounded by the dimension of the function space.
-/

noncomputable section

namespace Pythagorean.Recovery

open Module

variable {H K V : Type} [CommGroup H] [Field K] [AddCommGroup V] [Module K V]

def forgetUnits (χ : H →* Kˣ) : H →* K where
  toFun g := χ g
  map_one' := by rw [map_one]; rfl
  map_mul' g h := by rw [map_mul]; rfl

theorem forgetUnits_injective : Function.Injective (forgetUnits (H := H) (K := K)) := by
  intro χ ψ he
  apply MonoidHom.ext
  intro g
  apply Units.ext
  exact DFunLike.congr_fun he g

theorem finite_characters [Fintype H] : Finite (H →* Kˣ) := by
  have : Finite (H →* K) := (linearIndependent_monoidHom H K).finite
  exact Finite.of_injective _ forgetUnits_injective

namespace ProjectiveAction

variable (S : ProjectiveAction H K V) (L : Subgroup H)

def restrict : H →* (L →* Kˣ) where
  toFun y := (S.β y).comp L.subtype
  map_one' := by
    apply MonoidHom.ext
    intro x
    change S.β 1 x.val = 1
    rw [map_one]
    rfl
  map_mul' a b := by
    apply MonoidHom.ext
    intro x
    change S.β (a*b) x.val = S.β a x.val * S.β b x.val
    rw [map_mul]
    rfl

abbrev Image := (S.restrict L).range

theorem finite_image [Fintype L] : Finite (S.Image L) := by
  have : Finite (L →* Kˣ) := finite_characters
  exact Finite.of_injective Subtype.val Subtype.val_injective

def eval (x : L) : S.Image L →* K where
  toFun c := c.val x
  map_one' := rfl
  map_mul' _ _ := rfl

theorem eval_injective : Function.Injective (S.eval L) := by
  intro x y he
  apply Subtype.ext
  by_contra hn
  obtain ⟨a,ha⟩ := S.separates _ _ hn
  exact ha (Units.ext (DFunLike.congr_fun he ((S.restrict L).rangeRestrict a)))

theorem card_image [Fintype L] [Fintype (S.Image L)] :
    Fintype.card L ≤ Fintype.card (S.Image L) := by
  have h := (linearIndependent_monoidHom (S.Image L) K).comp _ (S.eval_injective L)
  simpa only [Module.finrank_pi] using h.fintype_card_le_finrank

end ProjectiveAction

end Pythagorean.Recovery
