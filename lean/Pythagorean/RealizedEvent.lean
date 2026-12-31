import Pythagorean.CommutingAlgebra
import Pythagorean.ApplyMultiple
import Pythagorean.SquareWeight

/-!
# Transferring the nonzero tuple and its escape to the group algebra
-/

noncomputable section

namespace Pythagorean.Commuting

open Labels Set

variable {A K R M ι : Type} [AddCommGroup A] [Field K] [Module K A]
  [CommRing R] [Algebra K R] [AddCommGroup M] [Module R M]
  {u : ι → Weights} {P : Ultrafilter ι} {F : D → AddAut A} {g : D → Rˣ}
  {e : A ≃+ M} {x z t : A}

theorem Realization.escapes (h : Realization K F g e) (hf : CommutingOperators F u P) :
    Escaping g M u P := by
  intro v hv w
  have hn : e.symm v ≠ 0 := by
    intro h₀
    exact hv ((e.apply_symm_apply _).symm.trans ((congrArg e h₀).trans (map_zero _)))
  apply (hf.first _ hn (e.symm w)).mono
  intro p hp
  apply e.injective
  rw [h.lift,e.apply_symm_apply,e.apply_symm_apply]
  exact hp

theorem Realization.evidence (h : Realization K F g e) (hf : CommutingOperators F u P)
    (hs : Active F u P x z t) (hz : z ≠ 0) :
    ∃ I : Ideal R, I ≠ ⊤ ∧ Evidence g I (operatorEvent F x z t) (e x) (e z) (e t) := by
  let I := ann R (e x)
  have hx : Common I (e x) := ⟨fun _ => Iff.rfl⟩
  have hz' : Common I (e z) := ⟨fun r => (h.equivalent hf hs r).1⟩
  have ht : Common I (e t) := ⟨fun r => (h.equivalent hf hs r).2⟩
  refine ⟨I,?_,hx,hz',ht,?_⟩
  · intro he
    have hh := (hz'.iff_zero 1).mp (by rw [he]; trivial)
    rw [one_smul] at hh
    exact hz (e.injective (hh.trans (map_zero _).symm))
  · intro p hp
    change F (legOne p) x + F (legTwo p) z + t = 0 at hp
    have hh := congrArg e hp
    rw [map_add,map_add,h.lift,h.lift,map_zero] at hh
    exact hh

theorem Realization.finite_normalized {A M R : Type} [AddCommGroup A] [Module ℚ A]
    [AddCommGroup M] [CommRing R] [Algebra ℚ R] [Module R M]
    {F : D → AddAut A} {g : D → Rˣ} {e : A ≃+ M} {z : A}
    (h : Realization ℚ F g e)
    (hf : (range fun q => (deform g square q:R) • e z).Finite) :
    (range fun q : D => (q.val^2)⁻¹ • F q z).Finite := by
  apply (hf.image e.symm).subset
  rintro _ ⟨q,rfl⟩
  refine ⟨_,⟨q,rfl⟩,?_⟩
  apply e.injective
  rw [e.apply_symm_apply,h.linear,h.lift,← mul_smul]
  have hh : (deform g square q:R) = algebraMap ℚ R ((q.val^2)⁻¹) * (g q:R) := by
    rw [deform,div_eq_mul_inv,mul_comm,Units.val_mul,← map_inv (scalar R square),scalar_val]
    change _ * (g q:R) = _
    congr 1
    exact congrArg (algebraMap ℚ R) (by rw [map_inv]; rfl)
  dsimp only
  rw [hh]

end Pythagorean.Commuting

