import Pythagorean.NormalCoordinates

/-!
# Specialization of the polynomial subalgebra at the origin
-/

noncomputable section

namespace Pythagorean.Faces

open MvPolynomial Set

variable {L E I : Type} [Field L] [Field E] [Algebra L E]

theorem evaluate_at_zero (k : Type) [Field k] [Algebra k L] [Algebra k E]
    [IsScalarTower k L E] {x : I → E} (h : AlgebraicIndependent L x) :
    let U := Algebra.adjoin L (range x)
    ∃ (f : MvPolynomial I k →+* U) (g : U →ₐ[L] L),
      (∀ p, algebraMap U E (f p) = aeval x p) ∧
      ∀ p, g (f p) = algebraMap k L (eval (0 : I → k) p) := by
  let f := h.aevalEquiv.toAlgHom.toRingHom.comp (MvPolynomial.map (algebraMap k L))
  let g := (aeval (0 : I → L)).comp h.aevalEquiv.symm.toAlgHom
  refine ⟨f,g,?_,?_⟩
  · intro p
    change algebraMap _ _ (h.aevalEquiv (MvPolynomial.map (algebraMap k L) p)) = _
    rw [h.algebraMap_aevalEquiv,aeval_eq_eval₂Hom,eval₂Hom_map_hom,
      ← IsScalarTower.algebraMap_eq k L E]
    rfl
  intro p
  change aeval (0 : I → L) (h.aevalEquiv.symm
    (h.aevalEquiv (MvPolynomial.map (algebraMap k L) p))) = _
  rw [AlgEquiv.symm_apply_apply,map_eval]
  have he : algebraMap k L ∘ (0 : I → k) = (0 : I → L) := by ext; simp
  rw [he]
  rfl

theorem integral_in_subalgebra {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
    (f : R →+* S) (g : T →+* S) (h : R →+* T)
    (hi : Function.Injective g) (hc : ∀ r, f r = g (h r))
    {x : T} (hx : f.IsIntegralElem (g x)) : h.IsIntegralElem x := by
  obtain ⟨p,hp,he⟩ := hx
  refine ⟨p,hp,hi ?_⟩
  rw [Polynomial.hom_eval₂,map_zero,show g.comp h = f from RingHom.ext fun r => (hc r).symm,he]

end Pythagorean.Faces

