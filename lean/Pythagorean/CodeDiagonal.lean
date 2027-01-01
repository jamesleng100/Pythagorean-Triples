import Pythagorean.CodeResidual
import Pythagorean.CrossEliminate

/-!
# From independent scalar tests to the diagonal

For one fixed marginal law all vectors lie in a single separable
Hilbert space. Orthogonality to almost every other list of generators
implies orthogonality to the list at the draw itself.
-/

noncomputable section

namespace Pythagorean.Codes

open Set Submodule ContinuousLinearMap
open scoped InnerProductSpace InnerProduct

variable {H ι : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {v : ι → H}

open MeasureTheory Filter Cross
open scoped InnerProduct

variable {Y : Type} [MeasurableSpace Y] {ρ : Measure Y} [IsProbabilityMeasure ρ]

theorem scalar_residual {κ : Type} {J : Set ℕ} {e : ℕ → H}
    (he : Orthonormal ℂ (fun n : J => e n)) (u : ι → H) (w : κ → H) :
    ScalarTest J e u w ↔ ∀ i j, ⟪w j,u i - (hull (fun n : J => e n)).starProjection (u i)⟫_ℂ = 0 := by
  have hs (i j) :
      HasSum (J.indicator (fun n => ⟪e n,u i⟫_ℂ * ⟪w j,e n⟫_ℂ))
        ⟪w j,(hull (fun n : J => e n)).starProjection (u i)⟫_ℂ := by
    apply hasSum_subtype_iff_indicator.mp
    exact series he _ _
  constructor
  · intro h i j
    rw [inner_sub_right,(h i j).unique (hs i j),sub_self]
  intro h i j
  have hh := h i j
  rw [inner_sub_right,sub_eq_zero] at hh
  rw [hh]
  exact hs i j

theorem scalar_diagonal [SecondCountableTopology H] {J : Y → Set ℕ}
    {e : Y → ℕ → H} {u : Y → ι → H}
    (he : ∀ᵐ y ∂ρ, Orthonormal ℂ (fun n : J y => e y n))
    (h : ∀ᵐ y ∂ρ, ∀ᵐ z ∂ρ, ScalarTest (J y) (e y) (u y) (u z)) :
    ∀ᵐ y ∂ρ, ScalarTest (J y) (e y) (u y) (u y) := by
  filter_upwards [he,h,own_space ρ (fun z => hull (u z))] with y hy hh hp
  apply (scalar_residual hy _ _).mpr
  intro i
  refine normal_iff.mp (hp _ ?_)
  filter_upwards [hh] with z hz
  exact normal_iff.mpr ((scalar_residual hy _ _).mp hz i)

theorem scalar_total {A : Submodule ℂ H} [A.HasOrthogonalProjection]
    {J : Set ℕ} {e : ℕ → H} {u : ι → H}
    (hu : Fills A u) (he : Orthonormal ℂ (fun n : J => e n)) (ha : ∀ n ∈ J, e n ∈ A)
    (h : ScalarTest J e u u) {w : H} (hw : w ∈ A)
    (hz : ∀ n ∈ J, ⟪e n,w⟫_ℂ = 0) : w = 0 := by
  have hh := (residual_test hu hu he ha).mpr h w hw hz
  exact (inner_self_eq_zero (𝕜 := ℂ)).mp ((A.mem_orthogonal w).mp hh w hw)

end Pythagorean.Codes

