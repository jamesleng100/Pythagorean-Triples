import Mathlib

/-!
# Complex Markov operators of a pair of random variables
-/

noncomputable section

namespace Pythagorean.Cross

open MeasureTheory Filter Set ContinuousLinearMap
open scoped InnerProductSpace InnerProduct ComplexConjugate

variable {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
  {σ : Measure Ω} {μ : Measure X} {ν : Measure Y}
  {a : Ω → X} {b : Ω → Y}

abbrev Space {X : Type} [MeasurableSpace X] (μ : Measure X) := Lp ℂ 2 μ

def lift (ha : MeasurePreserving a σ μ) : Space μ →L[ℂ] Space σ :=
  (Lp.compMeasurePreservingₗᵢ ℂ a ha).toContinuousLinearMap

theorem lift_apply (ha : MeasurePreserving a σ μ) (v : Space μ) :
    ⇑(lift ha v) =ᵐ[σ] v ∘ a := Lp.coeFn_compMeasurePreserving v ha

theorem lift_norm (ha : MeasurePreserving a σ μ) (v : Space μ) : ‖lift ha v‖ = ‖v‖ :=
  (Lp.compMeasurePreservingₗᵢ ℂ a ha).norm_map v

def markov (ha : MeasurePreserving a σ μ) (hb : MeasurePreserving b σ ν) :
    Space ν →L[ℂ] Space μ :=
  (lift ha)† ∘L lift hb

set_option maxHeartbeats 900000 in
theorem markov_inner (ha : MeasurePreserving a σ μ) (hb : MeasurePreserving b σ ν)
    (u : Space μ) (v : Space ν) : ⟪u,markov ha hb v⟫_ℂ = ⟪lift ha u,lift hb v⟫_ℂ :=
  adjoint_inner_right (lift ha) u (lift hb v)

theorem markov_adjoint (ha : MeasurePreserving a σ μ) (hb : MeasurePreserving b σ ν) :
    (markov ha hb)† = markov hb ha := by
  rw [markov,adjoint_comp,adjoint_adjoint]
  rfl

def coeff (a : Ω → X) (b : Ω → Y) (u : Space μ) (v : Space ν) (t : Ω) :=
  conj (u (a t)) * v (b t)

theorem coeff_ae (ha : MeasurePreserving a σ μ) (hb : MeasurePreserving b σ ν)
    (u : Space μ) (v : Space ν) :
    (fun t => ⟪lift ha u t,lift hb v t⟫_ℂ) =ᵐ[σ] coeff a b u v := by
  filter_upwards [lift_apply ha u,lift_apply hb v] with t hu hv
  rw [RCLike.inner_apply',hu,hv]
  rfl

theorem coeff_integrable (ha : MeasurePreserving a σ μ) (hb : MeasurePreserving b σ ν)
    (u : Space μ) (v : Space ν) : Integrable (coeff a b u v) σ :=
  (L2.integrable_inner (𝕜 := ℂ) (lift ha u) (lift hb v)).congr (coeff_ae ha hb u v)

theorem markov_coefficient (ha : MeasurePreserving a σ μ) (hb : MeasurePreserving b σ ν)
    (u : Space μ) (v : Space ν) :
    ⟪u,markov ha hb v⟫_ℂ = ∫ t, coeff a b u v t ∂σ := by
  rw [markov_inner,L2.inner_def]
  exact integral_congr_ae (coeff_ae ha hb u v)

end Pythagorean.Cross

