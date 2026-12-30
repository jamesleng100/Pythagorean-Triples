import Pythagorean.Proportional

/-!
# The commutator of a projective representation of an abelian group

Use uniqueness of the scalar to obtain bi-multiplicativity without
fixing a normalization of the section.
-/

noncomputable section

namespace Pythagorean.Projective

variable {H K V : Type} [CommGroup H] [Field K] [AddCommGroup V] [Module K V]

structure Family (H K V : Type) [CommGroup H] [Field K] [AddCommGroup V] [Module K V] where
  T : H → V ≃ₗ[K] V
  mul : ∀ g j, Proportional (T g * T j) (T (g*j))

namespace Bicharacter

variable (S : Family H K V)

theorem swap (a b : H) : Proportional (S.T b * S.T a) (S.T a * S.T b) := by
  have hh := S.mul b a
  rw [mul_comm b a] at hh
  exact hh.trans (S.mul a b).symm

def β (a b : H) : Kˣ := (swap S a b).choose

theorem law (a b : H) : Scales (S.T b * S.T a) (S.T a * S.T b) (β S a b) :=
  (swap S a b).choose_spec

variable [Nontrivial V]

theorem skew (a b : H) : β S a b = (β S b a)⁻¹ := (law S a b).unique (law S b a).symm

theorem second (a b c : H) : β S a (b*c) = β S a b * β S a c := by
  obtain ⟨d,hd⟩ := S.mul b c
  have h₁ := hd.symm.mul (Scales.refl (S.T a))
  have h₂ := (Scales.refl (S.T b)).mul (law S a c)
  have h₃ := (law S a b).mul (Scales.refl (S.T c))
  have h₄ := (Scales.refl (S.T a)).mul hd
  rw [mul_assoc] at h₁
  rw [mul_assoc,mul_assoc] at h₃
  have h := (law S a (b*c)).unique (h₁.trans (h₂.trans (h₃.trans h₄)))
  simp only [one_mul,mul_one] at h
  rw [h,mul_comm (β S a b) d,mul_left_comm (β S a c) d,inv_mul_cancel_left,mul_comm]

theorem first (a b c : H) : β S (a*b) c = β S a c * β S b c := by
  rw [skew,second,mul_inv_rev,← skew,← skew,mul_comm]

theorem one_second (a : H) : β S a 1 = 1 := by
  apply mul_left_cancel (a := β S a 1)
  rw [← second,mul_one,mul_one]

theorem one_first (a : H) : β S 1 a = 1 := by rw [skew,one_second,inv_one]

def character : H →* (H →* Kˣ) where
  toFun a := { toFun := β S a, map_mul' := second S a, map_one' := one_second S a }
  map_one' := MonoidHom.ext (one_first S)
  map_mul' a b := MonoidHom.ext (first S a b)

end Bicharacter

end Pythagorean.Projective
