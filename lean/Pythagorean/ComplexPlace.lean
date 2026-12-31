import Mathlib

/-!
# Putting countably many data into the complex field

Choose an embedding of transcendence bases and extend to an
algebraic extension. No size assumption on the original domain
will be needed when this is applied to a scalar equation.
-/

noncomputable section

namespace Pythagorean.Commuting

open Cardinal Set

theorem complex_place (F : Type) [Field F] [Algebra ℚ F] [Countable F] :
    Nonempty (F →+* ℂ) := by
  obtain ⟨s,hs⟩ := exists_isTranscendenceBasis ℚ F
  obtain ⟨t,ht⟩ := exists_isTranscendenceBasis ℚ ℂ
  have hℂ : ℵ₀ < #ℂ := by rw [mk_complex]; exact aleph0_lt_continuum
  have hc := IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt'
    _ ht mk_le_aleph0 hℂ
  have hst : #s ≤ #t := mk_le_aleph0.trans (hℂ.le.trans hc.le)
  obtain ⟨e⟩ := hst
  have hw := ht.1.comp e e.injective
  let A := Algebra.adjoin ℚ (range ((↑) : s → F))
  let φ : A →ₐ[ℚ] ℂ := (MvPolynomial.aeval (((↑) : t → ℂ) ∘ e)).comp
    hs.1.aevalEquiv.symm.toAlgHom
  have hi : Function.Injective φ := (algebraicIndependent_iff_injective_aeval.mp hw).comp
    hs.1.aevalEquiv.symm.injective
  letI : Algebra A ℂ := φ.toRingHom.toAlgebra
  letI : Module.IsTorsionFree A ℂ := Module.isTorsionFree_iff_algebraMap_injective.mpr hi
  letI : Algebra.IsAlgebraic A F := hs.isAlgebraic
  exact ⟨(IsAlgClosed.lift (R := A) (S := F) (M := ℂ)).toRingHom⟩

theorem countable_algebra {S : Type} [CommRing S] [Algebra ℚ S] {s : Set S}
    (h : s.Countable) : Countable (Algebra.adjoin ℚ s) := by
  letI : Countable s := h.to_subtype
  haveI : Countable (MvPolynomial s ℚ) :=
    mk_le_aleph0_iff.mp (MvPolynomial.cardinalMk_le_max.trans
      (sup_le (sup_le mk_le_aleph0 mk_le_aleph0) le_rfl))
  rw [Algebra.adjoin_eq_range]
  exact (Set.countable_range (MvPolynomial.aeval (R := ℚ) ((↑) : s → S))).to_subtype

theorem domain_place (S : Type) [CommRing S] [IsDomain S] [Algebra ℚ S] [Countable S] :
    ∃ φ : S →+* ℂ, Function.Injective φ := by
  let F := FractionRing S
  let ψ := algebraMap S F
  letI : Algebra ℚ F := (ψ.comp (algebraMap ℚ S)).toAlgebra
  haveI : Countable F := by
    let d : S × S → F := fun p => ψ p.1 / ψ p.2
    apply Function.Surjective.countable (f := d)
    intro x
    obtain ⟨a,b,_,h⟩ := IsFractionRing.div_surjective S x
    exact ⟨(a,b),h⟩
  obtain ⟨φ⟩ := complex_place F
  exact ⟨φ.comp ψ,φ.injective.comp (IsFractionRing.injective S F)⟩

end Pythagorean.Commuting

