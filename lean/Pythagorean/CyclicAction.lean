import Pythagorean.Cyclic
import Pythagorean.Rationalize

/-!
# Functoriality of the cyclic module and its rationalization
-/

noncomputable section

namespace Pythagorean.Labels

open Set TensorProduct

variable {A H : Type} [AddCommGroup A] [Group H] (R : H →* AddAut A) (z : A)

theorem cyclic_mem (g : H) : R g z ∈ cyclic R z :=
  AddSubgroup.subset_closure ⟨g,rfl⟩

theorem cyclic_stable (g : H) {a : A} (ha : a ∈ cyclic R z) : R g a ∈ cyclic R z := by
  have h : cyclic R z ≤ (cyclic R z).comap (R g).toAddMonoidHom := by
    apply (AddSubgroup.closure_le _).mpr
    rintro _ ⟨d,rfl⟩
    change (R g * R d) z ∈ cyclic R z
    rw [← map_mul]
    exact cyclic_mem R z _
  exact h ha

def cyclicEquiv (g : H) : cyclic R z ≃ₗ[ℤ] cyclic R z where
  toFun x := ⟨R g x.val,cyclic_stable R z g x.2⟩
  invFun x := ⟨R g⁻¹ x.val,cyclic_stable R z g⁻¹ x.2⟩
  left_inv x := by
    apply Subtype.ext
    change (R g⁻¹ * R g) x.val = x.val
    rw [← map_mul, inv_mul_cancel, map_one]
    rfl
  right_inv x := by
    apply Subtype.ext
    change (R g * R g⁻¹) x.val = x.val
    rw [← map_mul, mul_inv_cancel, map_one]
    rfl
  map_add' x y := Subtype.ext (map_add (R g) x.val y.val)
  map_smul' n x := Subtype.ext (map_zsmul (R g) n x.val)

def cyclicAction : H →* (cyclic R z ≃ₗ[ℤ] cyclic R z) where
  toFun g := cyclicEquiv R z g
  map_one' := by
    apply LinearEquiv.ext
    intro x
    apply Subtype.ext
    change R 1 x.val = x.val
    rw [map_one]
    rfl
  map_mul' g j := by
    apply LinearEquiv.ext
    intro x
    apply Subtype.ext
    change R (g*j) x.val = R g (R j x.val)
    rw [map_mul]
    rfl

abbrev CyclicQ := SpanQ (cyclic R z)

def actionQ : H →* (CyclicQ R z ≃ₗ[ℚ] CyclicQ R z) where
  toFun g := (cyclicAction R z g).baseChange ℤ ℚ _ _
  map_one' := by rw [map_one,LinearEquiv.baseChange_one]
  map_mul' g j := by rw [map_mul,LinearEquiv.baseChange_mul]

abbrev intoQ := embedQ (cyclic R z)

theorem actionQ_integral (g : H) (x : cyclic R z) :
    actionQ R z g (intoQ R z x) = intoQ R z (cyclicAction R z g x) := rfl

theorem actionQ_symm (g : H) (x : cyclic R z) :
    (actionQ R z g).symm (intoQ R z x) =
      intoQ R z ((cyclicAction R z g).symm x) := by
  rw [LinearEquiv.symm_apply_eq,actionQ_integral,LinearEquiv.apply_symm_apply]

def baseLabel : cyclic R z := ⟨z,cyclic_self R z⟩

variable {R z}

theorem intoQ_injective (h : ∀ x ∈ cyclic R z, ∀ n : ℕ, 0 < n → n • x = 0 → x = 0) :
    Function.Injective (intoQ R z) := by
  intro a b he
  obtain ⟨n,hn,he'⟩ := embedQ_eq he
  have ha : n • (a-b).val = 0 := congrArg Subtype.val he'
  exact sub_eq_zero.mp (Subtype.ext (h _ (a-b).property _ hn ha))

end Pythagorean.Labels
