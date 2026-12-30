import Pythagorean.ProjectiveAction
import Pythagorean.LargeRank

/-!
# Turning scalar projective relations into character rows
-/

noncomputable section

namespace Pythagorean.Recovery.ProjectiveAction

open Set Module

variable {H K V : Type} [CommGroup H] [Field K] [AddCommGroup V] [Module K V]

private theorem row_identity {a b c r s X Y Z : K} (ha : a ≠ 0) (hx : X ≠ 0)
    (he : a * r * X + b * s * Y + c * Z = 0) :
    r = (-b / a * Y) * (s * X⁻¹) + (-c / a * Z) * X⁻¹ := by
  field_simp
  linear_combination he

variable (S : ProjectiveAction H K V) {η : D →* H} {x z t : V}

theorem rows_at {p : Param} (hp : p ∈ S.event η x z t) (f : Dual K V) :
    ∃ g h : Dual K V, ∀ d, f (S.T d x) ≠ 0 →
      (S.β (η (legOne p)) d : K) =
      g (S.T d z) * ((S.β (η (legTwo p)) d : K) * (f (S.T d x))⁻¹) +
      h (S.T d t) * (f (S.T d x))⁻¹ := by
  obtain ⟨a,b,c,ha,_,_,he⟩ := S.translate_equation hp
  let g := f.comp (S.T (η (legOne p))).symm.toLinearMap
  let h := g.comp (S.T (η (legTwo p))).toLinearMap
  refine ⟨(-b/a) • h,(-c/a) • g,?_⟩
  intro d hd
  have h₀ : g (S.T (η (legOne p)) (S.T d x)) = f (S.T d x) := by simp [g]
  have hh := congrArg g (he d)
  rw [map_add,map_add,map_smul,map_smul,map_smul,map_zero,h₀,
    smul_eq_mul,smul_eq_mul,smul_eq_mul] at hh
  exact row_identity ha hd hh

end Pythagorean.Recovery.ProjectiveAction
