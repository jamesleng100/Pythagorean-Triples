import Pythagorean.Packing
import Pythagorean.SeparateCharacters

/-!
# An atom for an abelian homomorphism forces finite image

A finite tuple of circle characters distinguishes any chosen finite
list of distinct values. Its singleton tests have the same overlap
bound for every such list.
-/

noncomputable section

namespace Pythagorean

open CompactCharacters Set

variable {G ι : Type} [CommGroup G] {u : ι → Weights} {P : Ultrafilter ι}
  {r : Param → D} {E : Set Param} {n : ℕ}

theorem Overlap.injection (h : Overlap E r n) (γ : D →* G) (b : G)
    (he : ∀ p ∈ E, γ (r p) = b) (q : Fin n → D) :
    ¬ Function.Injective (γ ∘ q) := by
  intro hi
  obtain ⟨χ,hχ⟩ := separate_list hi
  have hh : E ⊆ ((χ.comp γ) ∘ r) ⁻¹' {χ b} := fun p hp => congrArg χ (he p hp)
  obtain ⟨i,j,hn,x,h₁,h₂⟩ := h (χ.comp γ) {χ b} isClosed_singleton hh q
  have e : χ (γ (q i)) * x = χ (γ (q j)) * x :=
    (show χ (γ (q i)) * x = χ b from h₁).trans (show χ (γ (q j)) * x = χ b from h₂).symm
  exact hn (hχ (mul_right_cancel e))

theorem CompactTest.hom_atom (h : CompactTest u P r) (γ : D →* G) (b : G)
    (he : ¬ Rare u P {p | γ (r p) = b}) : (range γ).Finite := by
  classical
  obtain ⟨n,_,hn⟩ := h.overlap he
  by_contra hi
  have : Infinite (range γ) := Set.Infinite.to_subtype hi
  let f := Infinite.natEmbedding (range γ)
  let a := fun i : Fin n => f i.val
  choose q hq using fun i : Fin n => (a i).property
  apply hn.injection γ b (fun _ hp => hp) q
  intro i j he
  exact Fin.ext (f.injective (Subtype.ext ((hq i).symm.trans (he.trans (hq j)))))

end Pythagorean
