import Pythagorean.Proportional

/-!
# Scalars on a simple module

The center of its division ring of endomorphisms acts as a field.
A ring element whose action commutes with the whole ring gives a
linear endomorphism, and commutes with every linear endomorphism.
-/

noncomputable section

namespace Pythagorean.Projective.Schur

open scoped Classical

variable (R N : Type) [Ring R] [AddCommGroup N] [Module R N] [IsSimpleModule R N]

abbrev Scalars := Subring.center (Module.End R N)

scoped instance scalarField : Field (Scalars R N) :=
  (IsSimpleRing.isField_center (Module.End R N)).toField

scoped instance scalarModule : Module (Scalars R N) N :=
  Module.compHom N (Subring.center (Module.End R N)).subtype

variable {H : Type} [Group H]

def linearAction (a : H →* R) : H →* (N ≃ₗ[Scalars R N] N) where
  toFun g :=
    { toFun v := a g • v
      invFun v := a (g⁻¹) • v
      left_inv v := by dsimp only; rw [← mul_smul,← map_mul,inv_mul_cancel,map_one,one_smul]
      right_inv v := by dsimp only; rw [← mul_smul,← map_mul,mul_inv_cancel,map_one,one_smul]
      map_add' := smul_add _
      map_smul' c v := (map_smul c.val (a g) v).symm }
  map_one' := by
    apply LinearEquiv.ext
    intro v
    change a 1 • v = v
    rw [map_one,one_smul]
  map_mul' g j := by
    apply LinearEquiv.ext
    intro v
    change a (g*j) • v = a g • a j • v
    rw [map_mul,mul_smul]

theorem scalar (a : H →* R) (g : H)
    (hc : ∀ r : R, ∀ v : N, a g • r • v = r • a g • v) :
    Proportional (linearAction R N a g) 1 := by
  let f : Module.End R N := { toFun v := a g • v, map_add' := smul_add _, map_smul' := hc }
  have hf : f ∈ Subring.center (Module.End R N) := by
    apply Subring.mem_center_iff.mpr
    intro j
    apply LinearMap.ext
    intro v
    exact map_smul j (a g) v
  let c : Scalars R N := ⟨f,hf⟩
  have hn : c ≠ 0 := by
    have : Nontrivial N := IsSimpleModule.nontrivial R N
    obtain ⟨v,hv⟩ := exists_ne (0:N)
    intro he
    have h : a g • v = 0 := congrArg (fun x : Scalars R N => x.val v) he
    apply hv
    exact (linearAction R N a g).injective (h.trans (map_zero _).symm)
  exact ⟨Units.mk0 c hn,fun _ => rfl⟩

end Pythagorean.Projective.Schur
