import Pythagorean.ExtractPiece

/-!
# Selection of a single restricted phase without summing a measurable Fourier series
-/

noncomputable section

namespace Pythagorean.Extraction

open MeasureTheory Filter Set Components Cross Lines
open scoped InnerProductSpace InnerProduct ComplexConjugate

variable {X I : Type} {U : MeasurableSpace X} [m : MeasurableSpace X]
  {μ : Measure X} [IsProbabilityMeasure μ] {hu : U ≤ m}

open Codes

variable (s : I → Piece μ hu)

abbrev Bases (U : MeasurableSpace X) := {S : Set X // MeasurableSet[U] S}

def sections (i : I × Bases U) := ((s i.1).cut i.2.val i.2.property).vec

abbrev span := hull (sections s)

def Orth (w : Space μ) : Prop := ∀ i E hE, ⟪((s i).cut E hE).vec,w⟫_ℂ = 0

theorem orth_iff {w : Space μ} : Orth s w ↔ w ∈ (span s)ᗮ := by
  rw [span,Codes.normal_iff]
  exact ⟨fun h j => h _ _ _,fun h i E hE => h (i,⟨E,hE⟩)⟩

theorem local_zero [StandardBorelSpace X] [Countable I] {s : I → Piece μ hu}
    {w : Space μ} (h : Orth s w) :
    ∀ᵐ x ∂μ, ∀ i, x ∈ (s i).S → (s i).coef w x = 0 :=
  ae_all_iff.mpr fun i => (s i).coef_ae (h i)

theorem select {a w : Space μ} (hn : ⟪a,w⟫_ℂ ≠ 0)
    (hk : ∀ u v : Space μ, u = w-v → Orth s u →
      (∀ z, Orth s z → ⟪z,v⟫_ℂ = 0) → ⟪a,u⟫_ℂ = 0) :
    ∃ i E hE, ⟪a,((s i).cut E hE).vec⟫_ℂ ≠ 0 := by
  by_contra! h
  have ha : Orth s a := fun i E hE => inner_eq_zero_symm.mp (h i E hE)
  let V := span s
  let v := V.starProjection w
  have hv : v ∈ V := (V.orthogonalProjectionOnto w).property
  have ho : ∀ z, Orth s z → ⟪z,v⟫_ℂ = 0 :=
    fun z hz => (V.mem_orthogonal' _).mp ((orth_iff s).mp hz) v hv
  have he := hk (w-v) v rfl ((orth_iff s).mpr (V.sub_starProjection_mem_orthogonal w)) ho
  rw [inner_sub_right,ho a ha,sub_zero] at he
  exact hn he

theorem select_full {a w : Space μ} (hn : ⟪a,w⟫_ℂ ≠ 0)
    (hk : ∀ z : Space μ, Orth s z → ⟪w,z⟫_ℂ = 0) :
    ∃ i E hE, ⟪a,((s i).cut E hE).vec⟫_ℂ ≠ 0 := by
  apply select s hn
  rintro _ v rfl hv ho
  have hz : w-v = 0 := by
    apply (inner_self_eq_zero (𝕜 := ℂ)).mp
    rw [inner_sub_left,hk _ hv,inner_eq_zero_symm.mp (ho _ hv),sub_zero]
  rw [hz,inner_zero_right]

end Pythagorean.Extraction

