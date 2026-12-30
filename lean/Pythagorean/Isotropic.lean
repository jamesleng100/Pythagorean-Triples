import Pythagorean.CharacterCount

/-!
# An isotropic subgroup has infinite index in an infinite
# nondegenerate group

For an element of the subgroup the commutator character descends
to the quotient. Nondegeneracy makes this an injection.
-/

noncomputable section

namespace Pythagorean.Recovery.ProjectiveAction

variable {H K V : Type} [CommGroup H] [Field K] [AddCommGroup V] [Module K V]

theorem finite_of_subgroup (J : Subgroup H) [Finite J] [Finite (H ⧸ J)] : Finite H := by
  let π := QuotientGroup.mk' J
  choose j hj using QuotientGroup.mk'_surjective J
  let f := fun p : (H ⧸ J) × J => j p.1 * p.2.val
  have he : Function.Surjective f := by
    intro g
    have hm : (j (π g))⁻¹ * g ∈ J := by
      apply (QuotientGroup.eq_one_iff _).mp
      change π ((j (π g))⁻¹ * g) = 1
      have h : π (j (π g)) = π g := hj _
      rw [map_mul,map_inv,h,inv_mul_cancel]
    exact ⟨(π g,⟨_,hm⟩),mul_inv_cancel_left _ _⟩
  exact Finite.of_surjective f he

variable (S : ProjectiveAction H K V)

def transpose (x : H) : H →* Kˣ where
  toFun y := S.β y x
  map_one' := by rw [map_one]; rfl
  map_mul' y z := by rw [map_mul]; rfl

theorem infinite_quotient [Infinite H] (J : Subgroup H)
    (hJ : ∀ x ∈ J, ∀ y ∈ J, S.β y x = 1) : Infinite (H ⧸ J) := by
  classical
  by_contra! hf
  let _ : Fintype (H ⧸ J) := Fintype.ofFinite _
  have : Finite ((H ⧸ J) →* Kˣ) := finite_characters
  let f := fun x : J => QuotientGroup.lift J (S.transpose x.val)
    (show J ≤ (S.transpose x.val).ker from fun y hy => hJ _ x.2 y hy)
  have hi : Function.Injective f := by
    intro x y he
    apply Subtype.ext
    by_contra hn
    obtain ⟨a,ha⟩ := S.separates _ _ hn
    exact ha (DFunLike.congr_fun he (QuotientGroup.mk' J a))
  have : Finite J := Finite.of_injective _ hi
  have : Finite H := finite_of_subgroup J
  exact not_finite H

end Pythagorean.Recovery.ProjectiveAction
