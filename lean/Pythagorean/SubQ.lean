import Pythagorean.Rationalize
import Pythagorean.LabelGroup

/-!
# The inclusion of a subgroup stays injective after rationalizing

The ambient group can have torsion, so it is important to use the
localization criterion for equality and not assume the ambient
embedding into the rationalization is injective.
-/

noncomputable section

namespace Pythagorean.Labels

variable {A : Type} [AddCommGroup A] (M : AddSubgroup A)

def subQ : SpanQ M →ₗ[ℚ] SpanQ A :=
  let j : M →ₗ[ℤ] A := {
    toFun x := x.val
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
  }
  j.baseChange ℚ

theorem subQ_embed (a : M) : subQ M (embedQ M a) = embedQ A a.val := rfl

theorem subQ_zero {x : SpanQ M} (h : subQ M x = 0) : x = 0 := by
  obtain ⟨n,hn,a,ha⟩ := embedQ_clears x
  have he : embedQ A a.val = embedQ A 0 := by
    rw [← subQ_embed,← ha,map_nsmul,h,smul_zero,map_zero]
  obtain ⟨m,hm,hma⟩ := embedQ_eq he
  rw [sub_zero] at hma
  have h₀ : m • a = 0 := Subtype.ext hma
  have hmn : (↑(m*n):ℚ) ≠ 0 := by exact_mod_cast (mul_pos hm hn).ne'
  have h' : (↑(m*n):ℚ) • x = 0 := by
    rw [Nat.cast_smul_eq_nsmul,mul_smul,ha,← map_nsmul,h₀,map_zero]
  simpa only [inv_smul_smul₀ hmn,smul_zero] using congrArg (fun z => (↑(m*n):ℚ)⁻¹ • z) h'

theorem subQ_injective : Function.Injective (subQ M) := by
  intro x y h
  apply sub_eq_zero.mp
  exact subQ_zero _ (by rw [map_sub,h,sub_self])

end Pythagorean.Labels
