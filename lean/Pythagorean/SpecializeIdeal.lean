import Mathlib

/-!
# Specializing integral elements

The quotient ring is allowed to be larger than the base field.
Any element integral over the algebraically closed constant field
in this quotient is already a constant.
-/

noncomputable section

namespace Pythagorean.Faces

open Polynomial

variable {L R S : Type} [Field L] [CommRing R] [CommRing S]

theorem specialize_ideal [Algebra L R] [Algebra R S] [IsDomain S]
    [Algebra.IsIntegral R S] (f : R →ₐ[L] L)
    (hi : Function.Injective (algebraMap R S)) :
    ∃ I : Ideal S, I.IsPrime ∧ ∀ x : R,
      Ideal.Quotient.mk I (algebraMap R S x) =
        Ideal.Quotient.mk I (algebraMap R S (algebraMap L R (f x))) := by
  have hh : RingHom.ker (algebraMap R S) ≤ RingHom.ker f.toRingHom := by
    rw [(RingHom.injective_iff_ker_eq_bot _).mp hi]
    exact bot_le
  have : (RingHom.ker f.toRingHom).IsPrime := RingHom.ker_isPrime _
  obtain ⟨I,hI,he⟩ := Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain
    (RingHom.ker f.toRingHom) hh
  refine ⟨I,hI,fun x => ?_⟩
  apply sub_eq_zero.mp
  rw [← map_sub,← map_sub,Ideal.Quotient.eq_zero_iff_mem]
  change x - algebraMap L R (f x) ∈ I.comap (algebraMap R S)
  rw [he,RingHom.mem_ker]
  simp

theorem closed_root [IsDomain S] [IsAlgClosed L] (f : L →+* S) {x : S}
    (h : f.IsIntegralElem x) : ∃ a : L, f a = x := by
  let := f.toAlgebra
  have hi : IsIntegral L x := h
  obtain ⟨a,ha⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := L)
    (K := integralClosure L S)).2 (⟨x,hi⟩ : integralClosure L S)
  exact ⟨a,congrArg Subtype.val ha⟩

theorem integral_through_map {T L : Type} [CommRing T] [CommRing L]
    (g : R →+* S) (h : L →+* T) (φ : S →+* T) (ψ : R →+* L)
    (hc : ∀ r, φ (g r) = h (ψ r)) {x : S} (hx : g.IsIntegralElem x) :
    h.IsIntegralElem (φ x) := by
  obtain ⟨p,hp,he⟩ := hx
  refine ⟨p.map ψ,hp.map _,?_⟩
  have hh : h.comp ψ = φ.comp g := RingHom.ext fun r => (hc r).symm
  rw [eval₂_map,hh,← hom_eval₂,he,map_zero]

end Pythagorean.Faces

