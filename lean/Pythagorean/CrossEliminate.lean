import Pythagorean.CrossEvent

/-!
# Eliminating the part perpendicular to the shared lines

The sampling lemma at the end needs no integral of projections.
A countable dense subset of the common annihilator suffices.
-/

noncomputable section

namespace Pythagorean.Cross

open MeasureTheory Filter Set TopologicalSpace ContinuousLinearMap
open scoped InnerProduct InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem eliminate (A B : Submodule ℂ H) [A.HasOrthogonalProjection] [B.HasOrthogonalProjection]
    (hc : Commute A.starProjection B.starProjection)
    {V : Set H} (hv : ∀ v ∈ V, v ∈ B)
    (ht : ∀ w ∈ A, w ∈ B → (∀ v ∈ V, ⟪v,w⟫_ℂ = 0) → w = 0)
    {w : H} (ha : w ∈ A) (hw : ∀ v ∈ V, ⟪v,w⟫_ℂ = 0) : w ∈ Bᗮ := by
  have he : B.starProjection w ∈ A := by
    apply A.starProjection_eq_self_iff.mp
    have h : A.starProjection (B.starProjection w) = B.starProjection (A.starProjection w) :=
      DFunLike.congr_fun hc.eq w
    rwa [A.starProjection_eq_self_iff.mpr ha] at h
  have hz : B.starProjection w = 0 := by
    refine ht _ he (B.orthogonalProjectionOnto w).property ?_
    intro v h
    rw [← B.inner_starProjection_left_eq_right,B.starProjection_eq_self_iff.mpr (hv v h)]
    exact hw v h
  simpa only [hz,sub_zero] using B.sub_starProjection_mem_orthogonal w

theorem cull {A B : Submodule ℂ H} [A.HasOrthogonalProjection] [B.HasOrthogonalProjection]
    (hc : Commute A.starProjection B.starProjection)
    {V : Set H} (hv : ∀ v ∈ V, v ∈ B)
    (ht : ∀ w ∈ A, w ∈ B → (∀ v ∈ V, ⟪v,w⟫_ℂ = 0) → w = 0)
    {w : H} (ha : w ∈ A) (hw : ∀ v ∈ V, w ∈ B ∨ ⟪v,w⟫_ℂ = 0) :
    w ∈ B ∨ w ∈ Bᗮ := by
  by_cases hb : w ∈ B
  · exact Or.inl hb
  exact Or.inr (eliminate A B hc hv ht ha fun v h => (hw v h).resolve_left hb)

variable [SecondCountableTopology H] {X : Type} [MeasurableSpace X] {μ : Measure X}
  [IsProbabilityMeasure μ]

theorem own_space (μ : Measure X) [IsProbabilityMeasure μ] (A : X → Submodule ℂ H) :
    ∀ᵐ x ∂μ, ∀ w, (∀ᵐ y ∂μ, w ∈ (A y)ᗮ) → w ∈ (A x)ᗮ := by
  exact simultaneous_on (V := {w | ∀ᵐ y ∂μ, w ∈ (A y)ᗮ}) (p := fun x w => w ∈ (A x)ᗮ)
    (fun x => (A x).isClosed_orthogonal) (fun _ h => h)

theorem sampling_total (A : X → Submodule ℂ H) (V : X → Set H)
    (h : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, ∀ w ∈ A x, (∀ v ∈ V x, ⟪v,w⟫_ℂ = 0) → w ∈ (A y)ᗮ) :
    ∀ᵐ x ∂μ, ∀ w ∈ A x, (∀ v ∈ V x, ⟪v,w⟫_ℂ = 0) → w = 0 := by
  filter_upwards [own_space μ A,h] with x hx hh w hw hv
  have he := hx w (hh.mono fun _ hy => hy w hw hv)
  exact (inner_self_eq_zero (𝕜 := ℂ)).mp (((A x).mem_orthogonal w).mp he w hw)

end Pythagorean.Cross

