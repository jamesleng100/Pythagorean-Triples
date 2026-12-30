import Mathlib.Algebra.Group.End

/-!
# Multiplicative composition of additive automorphisms

Mathlib uses additive notation on AddAut. We use multiplicative notation
inside the label namespace so a representation is an ordinary group homomorphism.
-/

namespace Pythagorean.Labels

scoped instance labelGroup (A : Type*) [Add A] : Group (AddAut A) where
  mul g h := AddEquiv.trans h g
  one := AddEquiv.refl _
  inv := AddEquiv.symm
  mul_assoc _ _ _ := rfl
  one_mul _ := rfl
  mul_one _ := rfl
  inv_mul_cancel := AddEquiv.self_trans_symm

end Pythagorean.Labels
