import Pythagorean.Spectrum

/-!
# Orthogonality for the circle-valued dual of a finite abelian group
-/

noncomputable section

namespace Pythagorean.Spectrum

open Finset

variable {G : Type} [CommGroup G]

def asComplex (χ : G →* Circle) : G →* ℂ where
  toFun x := χ x
  map_one' := by rw [map_one,Circle.coe_one]
  map_mul' x y := by rw [map_mul,Circle.coe_mul]

theorem finite_dual (G : Type) [CommGroup G] [Fintype G] : Finite (G →* Circle) := by
  have : Finite (G →* ℂ) := (linearIndependent_monoidHom G ℂ).finite
  apply Finite.of_injective (asComplex (G := G))
  intro χ ψ he
  exact MonoidHom.ext fun x => Subtype.ext (DFunLike.congr_fun he x)

theorem separate_circle {x : G} (hx : x ≠ 1) : ∃ χ : G →* Circle, χ x ≠ 1 := by
  obtain ⟨f,hf⟩ := CompactCharacters.separate hx
  let χ : G →* Circle := {
    toFun y := AddCircle.toCircle (f y).toAdd
    map_mul' y z := by rw [map_mul]; exact AddCircle.toCircle_add _ _
    map_one' := by rw [map_one]; exact AddCircle.toCircle_zero
  }
  refine ⟨χ,fun he => hf ?_⟩
  have hh : (f x).toAdd = (f 1).toAdd :=
    AddCircle.injective_toCircle one_ne_zero (he.trans (map_one χ).symm)
  exact congrArg Multiplicative.ofAdd hh

theorem character_sum [Fintype G] {χ : G →* Circle} (hχ : χ ≠ 1) :
    (∑ x : G, (χ x:ℂ)) = 0 := by
  obtain ⟨y,hy⟩ : ∃ y, χ y ≠ 1 := by
    by_contra! hn
    exact hχ (MonoidHom.ext hn)
  have h : (χ y:ℂ) * (∑ x, (χ x:ℂ)) = ∑ x, (χ x:ℂ) := by
    rw [Finset.mul_sum]
    refine Eq.trans ?_ (Equiv.sum_comp (Equiv.mulLeft y) (fun x => (χ x:ℂ)))
    exact sum_congr rfl fun x _ => (map_mul (asComplex χ) y x).symm
  by_contra hn
  exact hy (Subtype.ext (mul_right_cancel₀ hn (h.trans (one_mul _).symm)))

theorem dual_sum [Fintype (G →* Circle)] {x : G} (hx : x ≠ 1) :
    (∑ χ : G →* Circle, (χ x:ℂ)) = 0 := by
  obtain ⟨χ,hχ⟩ := separate_circle hx
  have h : (χ x:ℂ) * (∑ ψ : G →* Circle, (ψ x:ℂ)) = ∑ ψ : G →* Circle, (ψ x:ℂ) := by
    rw [Finset.mul_sum]
    exact Equiv.sum_comp (Equiv.mulLeft χ) (fun ψ => (ψ x:ℂ))
  by_contra hn
  exact hχ (Subtype.ext (mul_right_cancel₀ hn (h.trans (one_mul _).symm)))

theorem dual_card (G : Type) [CommGroup G] [Fintype G] [Fintype (G →* Circle)] :
    Fintype.card (G →* Circle) = Fintype.card G := by
  classical
  have a (x : G) : (∑ χ : G →* Circle, (χ x:ℂ)) =
      if x = 1 then (Fintype.card (G →* Circle) : ℂ) else 0 := by
    by_cases hx : x = 1
    · simp [hx]
    rw [if_neg hx,dual_sum hx]
  have b (χ : G →* Circle) : (∑ x : G, (χ x:ℂ)) =
      if χ = 1 then (Fintype.card G : ℂ) else 0 := by
    by_cases hχ : χ = 1
    · simp [hχ]
    rw [if_neg hχ,character_sum hχ]
  have he : (∑ x : G, ∑ χ : G →* Circle, (χ x:ℂ)) =
      ∑ χ : G →* Circle, ∑ x : G, (χ x:ℂ) := sum_comm
  simp only [a,b,sum_ite_eq',mem_univ,if_true] at he
  exact_mod_cast he

end Pythagorean.Spectrum
