import Pythagorean.SchurScalars

/-!
# On a simple group algebra module, an operator from the group
# that commutes with the group acts by a central scalar
-/

noncomputable section

namespace Pythagorean.Projective.Schur

open scoped MonoidAlgebra

variable (k H N : Type) [Field k] [Group H] [AddCommGroup N]
  [Module (MonoidAlgebra k H) N] [IsSimpleModule (MonoidAlgebra k H) N]

abbrev groupAction := linearAction (MonoidAlgebra k H) N (MonoidAlgebra.of k H)

theorem groupAction_apply (g : H) (v : N) :
    groupAction k H N g v = MonoidAlgebra.of k H g • v := rfl

theorem central (g : H) (hc : ∀ j, Commute (groupAction k H N g) (groupAction k H N j)) :
    Proportional (groupAction k H N g) 1 := by
  apply scalar
  intro r
  induction r using MonoidAlgebra.induction_on with
  | of j =>
    intro v
    exact DFunLike.congr_fun (hc j).eq v
  | add a b ha hb =>
    intro v
    rw [add_smul,smul_add,ha,hb,add_smul]
  | smul c a ha =>
    intro v
    rw [Algebra.smul_def,mul_smul,mul_smul,← mul_smul,
      ← (Algebra.commutes c (MonoidAlgebra.of k H g)).eq,mul_smul,ha]

end Pythagorean.Projective.Schur
