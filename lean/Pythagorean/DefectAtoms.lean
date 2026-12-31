import Pythagorean.BoundedOnEvent
import Pythagorean.HomAtom
import Pythagorean.IntegerCoordinates
import Pythagorean.DefectQuotient

/-!
# Atom rigidity for maps of finite defect

First pass to the quotient by all errors, where the map is a
homomorphism. Once this quotient image is finite, the original image
lies in a finitely generated group. Homogenize each integer coordinate
and use the translation test again.
-/

noncomputable section

namespace Pythagorean

open Set Labels

variable {G ι : Type} [CommGroup G] {u : ι → Weights} {P : Ultrafilter ι}
  {r : Param → D} {γ : D → G}

theorem CompactTest.finite_defect (h : CompactTest u P r) (hd : FiniteDefect γ)
    (b : G) (hb : ¬ Rare u P {p | γ (r p) = b}) : (range γ).Finite := by
  obtain ⟨B,f,hf,hh⟩ := hd.quotient
  let π := QuotientGroup.mk' (Subgroup.closure (B : Set G))
  have he : ¬ Rare u P {p | f (r p) = π b} := by
    intro hr
    apply hb
    exact hr.mono fun p hp => (hf _).trans (congrArg π hp)
  obtain ⟨s,hs⟩ := hh (h.hom_atom f _ he)
  let S := Subgroup.closure (s : Set G)
  let g := fun q => (⟨γ q,hs q⟩ : S)
  have hg : FiniteDefect g := hd.restrict_range S hs
  have hne : {p | γ (r p) = b}.Nonempty := by
    by_contra hn
    exact hb ((Rare.empty u P).mono fun p hp => (hn ⟨p,hp⟩).elim)
  obtain ⟨p₀,h₀⟩ := hne
  have ht : (range g).Finite := by
    apply finite_of_integer_coordinates
    intro χ
    obtain ⟨C,hC,hb'⟩ := (hg.map χ).real_bound
    apply finite_of_int_bound
    refine h.real_defect hb (fun q => Labels.toReal (χ (g q))) hC hb'
      (Labels.toReal (χ (g (r p₀)))) ?_
    intro p hp
    exact congrArg (fun v => Labels.toReal (χ v))
      (show g (r p) = g (r p₀) from Subtype.ext
        ((show γ (r p) = b from hp).trans (show γ (r p₀) = b from h₀).symm))
  exact (ht.image Subtype.val).subset fun _ ⟨q,hq⟩ => ⟨g q,⟨q,rfl⟩,hq⟩

theorem CompactTest.finite_atom (h : CompactTest u P r) (hd : FiniteDefect γ)
    (B : Finset G) (hb : ¬ Rare u P {p | γ (r p) ∈ B}) : (range γ).Finite := by
  by_contra hn
  apply hb
  have hr (b : G) : Rare u P {p | γ (r p) = b} :=
    Classical.byContradiction fun he => hn (h.finite_defect hd b he)
  have he : Rare u P (⋃ b ∈ B, {p | γ (r p) = b}) := Rare.finiteUnion fun b _ => hr b
  exact he.mono fun p hp => mem_iUnion₂.mpr ⟨_,hp,rfl⟩

theorem RotationTest.atoms (h : RotationTest u P) : AtomProblem u P := by
  intro G _ _ γ hd B hb
  have h₁ : CompactTest u P legOne := h.first
  have he := h₁.finite_atom hd B hb
  exact ⟨he.toFinset,fun q => he.mem_toFinset.mpr ⟨q,rfl⟩⟩

end Pythagorean
