import Mathlib

/-!
# Scalar series for the projection onto an orthonormal system

Use an arbitrary index type. Later it will be a subset of the
natural numbers varying with the base point.
-/

noncomputable section

namespace Pythagorean.Codes

open Set Submodule ContinuousLinearMap
open scoped InnerProductSpace InnerProduct

variable {H ι : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {v : ι → H}

abbrev hull (v : ι → H) : Submodule ℂ H :=
  ((Submodule.span ℂ (Set.range v))ᗮ)ᗮ

theorem inside (v : ι → H) (i : ι) : v i ∈ hull v :=
  (Submodule.span ℂ (Set.range v)).le_orthogonal_orthogonal
    (Submodule.subset_span (mem_range_self i))

theorem normal_iff {w : H} : w ∈ (hull v)ᗮ ↔ ∀ i, ⟪v i,w⟫_ℂ = 0 := by
  constructor
  · exact fun h i => ((hull v).mem_orthogonal _).mp h _ (inside v i)
  intro h
  have hl : Submodule.span ℂ (Set.range v) ≤ (Submodule.span ℂ {w})ᗮ := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i,rfl⟩
    exact mem_orthogonal_singleton_iff_inner_left.mpr (h i)
  have hw : w ∈ (Submodule.span ℂ (Set.range v))ᗮ := by
    refine Submodule.orthogonal_le hl ?_
    exact (Submodule.le_orthogonal_orthogonal _) (Submodule.mem_span_singleton_self w)
  exact (Submodule.le_orthogonal_orthogonal _) hw

theorem hull_le {V : Submodule ℂ H} [V.HasOrthogonalProjection]
    (h : ∀ i, v i ∈ V) : hull v ≤ V := by
  have he : Submodule.span ℂ (Set.range v) ≤ V :=
    Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact h i)
  exact (Submodule.orthogonal_orthogonal_monotone he).trans_eq V.orthogonal_orthogonal

theorem basis_for (hv : Orthonormal ℂ v) :
    ∃ b : HilbertBasis ι ℂ (hull v), ∀ i, (b i : H) = v i := by
  let u (i : ι) : hull v := ⟨v i,inside v i⟩
  have hu : Orthonormal ℂ u := ⟨hv.1,hv.2⟩
  have hsp : (Submodule.span ℂ (Set.range u))ᗮ = ⊥ := by
    refine eq_bot_iff.mpr fun w hw => ?_
    have he : (w:H) ∈ (hull v)ᗮ :=
      normal_iff.mpr fun i => (Submodule.mem_orthogonal _ _).mp hw _
        (Submodule.subset_span (mem_range_self i))
    have hz : (w:H) = 0 := (inner_self_eq_zero (𝕜 := ℂ)).mp
      (((hull v).mem_orthogonal _).mp he w w.property)
    exact Submodule.mem_bot.mpr (Subtype.ext hz)
  refine ⟨HilbertBasis.mkOfOrthogonalEqBot hu hsp,fun i => ?_⟩
  rw [HilbertBasis.coe_mkOfOrthogonalEqBot]
  rfl

theorem series (hv : Orthonormal ℂ v) (x y : H) :
    HasSum (fun i => ⟪v i,y⟫_ℂ * ⟪x,v i⟫_ℂ) ⟪x,(hull v).starProjection y⟫_ℂ := by
  obtain ⟨b,hb⟩ := basis_for hv
  let L := (innerSL ℂ x) ∘L (hull v).subtypeL
  have hs := L.hasSum (b.hasSum_orthogonalProjectionOnto y)
  have he (i : ι) : L (⟪(b i:H),y⟫_ℂ • b i) = ⟪v i,y⟫_ℂ * ⟪x,v i⟫_ℂ := by
    rw [map_smul,smul_eq_mul]
    change ⟪(b i:H),y⟫_ℂ * ⟪x,(b i:H)⟫_ℂ = _
    rw [hb]
  simp only [he] at hs
  exact hs

end Pythagorean.Codes

