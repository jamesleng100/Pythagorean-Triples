import Pythagorean.Radical

/-!
# Extension of scalars for projective operators

The dimension argument uses an infinite field. Tensor with an
algebraic closure only after passing to the simple quotient.
-/

noncomputable section

namespace Pythagorean.Projective

open TensorProduct

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
  (L : Type) [Field L] [Algebra K L]

def includeVector (K L V : Type) [Field K] [Field L] [Algebra K L]
    [AddCommGroup V] [Module K V] : V →ₗ[K] L ⊗[K] V := TensorProduct.mk K L V 1

theorem includeVector_injective :
    Function.Injective (includeVector K L V) := by
  obtain ⟨f,hf⟩ := Module.Projective.exists_dual_eq_one K (one_ne_zero : (1:L) ≠ 0)
  let g := (TensorProduct.lid K V).toLinearMap.comp (f.rTensor V)
  suffices Function.LeftInverse g (includeVector K L V) from this.injective
  intro v
  change f 1 • v = v
  rw [hf,one_smul]

theorem Proportional.extend {f g : V ≃ₗ[K] V} (h : Proportional f g) :
    Proportional (f.baseChange K L V V) (g.baseChange K L V V) := by
  obtain ⟨a,ha⟩ := h
  refine ⟨Units.map (algebraMap K L).toMonoidHom a,?_⟩
  intro w
  change f.baseChange K L V V w = algebraMap K L (a:K) • g.baseChange K L V V w
  induction w using TensorProduct.induction_on with
  | zero => rw [map_zero,map_zero,smul_zero]
  | tmul x v =>
    rw [LinearEquiv.baseChange_tmul,LinearEquiv.baseChange_tmul,ha,
      TensorProduct.smul_tmul',smul_eq_mul,← Algebra.smul_def,TensorProduct.smul_tmul]
  | add x y hx hy => rw [map_add,map_add,hx,hy,smul_add]

theorem commute_reflect {f g : V ≃ₗ[K] V}
    (h : Commute (f.baseChange K L V V) (g.baseChange K L V V)) : Commute f g := by
  apply LinearEquiv.ext
  intro v
  apply includeVector_injective (K := K) L
  exact DFunLike.congr_fun h.eq (includeVector K L V v)

namespace Model

variable (S : Model K V)

def extend : Model L (L ⊗[K] V) where
  U q := (S.U q).baseChange K L V V
  mul q r := by
    rw [← LinearEquiv.baseChange_mul]
    exact (S.mul q r).extend L
  radical q h := by
    have h₀ := (S.radical q fun r => commute_reflect L (h r)).extend L
    rwa [LinearEquiv.baseChange_one] at h₀
  bounded := by
    obtain ⟨e,he,h⟩ := S.bounded
    refine ⟨e,he,fun q => ?_⟩
    have hh := (h q).extend L
    rwa [LinearEquiv.baseChange_pow,LinearEquiv.baseChange_one] at hh

theorem extend_equiv (q r : D) (h : (S.extend L).η q = (S.extend L).η r) :
    S.η q = S.η r := by
  rw [← div_eq_one,← map_div,S.kernel]
  apply S.radical
  intro a
  rw [← div_eq_one,← map_div,(S.extend L).kernel] at h
  exact commute_reflect L (h.commutes ((S.extend L).U a))

end Model

end Pythagorean.Projective
