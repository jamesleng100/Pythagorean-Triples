import Pythagorean.SchurGroup
import Pythagorean.DifferenceSum
import Pythagorean.CentralTransfer

/-!
# Transferring the group action to the simple module
-/

noncomputable section

namespace Pythagorean.Labels

open Projective Projective.Schur

variable {H A : Type} [Group H] [AddCommGroup A] {R : H →* AddAut A}

def LinearOver (k : Type) [Field k] [Module k A] (R : H →* AddAut A) : Prop :=
  ∀ g (c : k) v, R g (c • v) = c • R g v

namespace LinearOver

variable {k : Type} [Field k] [Module k A] (h : LinearOver k R)

def rep : Representation k H A where
  toFun g := { toFun := R g, map_add' := map_add _, map_smul' := h g }
  map_one' := by
    apply LinearMap.ext
    intro v
    change R 1 v = v
    rw [map_one]
    rfl
  map_mul' g j := by
    apply LinearMap.ext
    intro v
    change R (g*j) v = R g (R j v)
    rw [map_mul]
    rfl

abbrev lift := h.rep.asModuleEquiv.symm

theorem lift_apply (g : H) (v : A) :
    h.lift (R g v) = MonoidAlgebra.of k H g • h.lift v :=
  h.rep.asModuleEquiv_symm_map_rho g v

theorem lift_action (g : H) (v : h.rep.asModule) :
    MonoidAlgebra.of k H g • v = h.lift (R g (h.lift.symm v)) := by
  rw [h.lift_apply,LinearEquiv.apply_symm_apply]

variable {N : Type} [AddCommGroup N] [Module (MonoidAlgebra k H) N]
  [IsSimpleModule (MonoidAlgebra k H) N] {x z t : A} {x' z' t' : N}

theorem respects
    (hi : ImageOf (MonoidAlgebra k H) (h.lift x) (h.lift z) (h.lift t) x' z' t') :
    Respects R (groupAction k H N) := by
  intro g j he
  apply LinearEquiv.ext
  apply hi.actions (MonoidAlgebra.of k H g) (MonoidAlgebra.of k H j)
  intro v
  rw [h.lift_action,h.lift_action,he]

theorem nontrivial (c : H) {n : ℕ} (hn : (n:k) ≠ 0)
    (hx : R (c^n) x = x) (hz : R (c^n) z = z) (ht : R (c^n) t = t)
    (hi : ImageOf (MonoidAlgebra k H) (h.lift (R c x - x))
      (h.lift (R c z - z)) (h.lift (R c t - t)) x' z' t') :
    groupAction k H N c ≠ 1 := by
  have hu : IsUnit (n : MonoidAlgebra k H) := by
    have hh := (isUnit_iff_ne_zero.mpr hn).map (algebraMap k (MonoidAlgebra k H))
    rwa [map_natCast] at hh
  simp only [map_sub,h.lift_apply] at hi
  have hf (v : A) (hv : R (c^n) v = v) :
      (MonoidAlgebra.of k H c)^n • h.lift v = h.lift v := by
    rw [← map_pow,← h.lift_apply,hv]
  intro he
  apply hi.nontrivial_action hu (hf x hx) (hf z hz) (hf t ht)
  intro v
  exact DFunLike.congr_fun he v

end LinearOver

end Pythagorean.Labels
