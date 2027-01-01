import Pythagorean.CrossResidual
import Pythagorean.CrossTile

/-!
# Computing a diagonal Markov operator along a two-edge path

The first edge is in a row and the second in a column. With the
roles of the two opposite vertices reversed, the same identity
computes the adjoint of the diagonal along the other path.
-/

noncomputable section

namespace Pythagorean.Cross

open MeasureTheory Filter Set ContinuousLinearMap Relative
open scoped InnerProductSpace InnerProduct

variable {Ω X Y A B E H : Type} [MeasurableSpace Ω] [m : MeasurableSpace X]
  [n : MeasurableSpace Y] [a : MeasurableSpace A] [b : MeasurableSpace B]
  [e : MeasurableSpace E] [MeasurableSpace H] {σ : Measure Ω} {μ : Measure X}
  {ν : Measure Y} {α : Measure A} {β : Measure B} {η : Measure E} {δ : Measure H}
  [IsProbabilityMeasure σ] [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure α] [IsProbabilityMeasure β] [IsProbabilityMeasure η]
  [IsProbabilityMeasure δ]
  {π : Ω → X} {τ : Ω → Y} {i : X → A} {j : X → B} {l : Y → B} {k : Y → H}

theorem path (hp : MeasurePreserving π σ μ) (ht : MeasurePreserving τ σ ν)
    (hi : MeasurePreserving i μ α) (hj : MeasurePreserving j μ β)
    (hl : MeasurePreserving l ν β) (hk : MeasurePreserving k ν δ)
    (he : j ∘ π = l ∘ τ) (h : PreservesLaw σ μ π (n.comap τ) (b.comap j)) :
    markov hi hj ∘L markov hl hk = markov (hi.comp hp) (hk.comp ht) := by
  apply ContinuousLinearMap.ext
  intro v
  have hh (u : Space α) :
      ⟪u,markov hi hj (markov hl hk v)⟫_ℂ =
        ⟪u,markov (hi.comp hp) (hk.comp ht) v⟫_ℂ := by
    rw [markov_inner,← adjoint_inner_left (lift hj),markov_inner,markov_inner,
      lift_comp hi hp,lift_comp hk ht,← adjoint_inner_left (lift ht),residual hp ht hj hl he h]
  apply sub_eq_zero.mp
  refine (inner_self_eq_zero (𝕜 := ℂ)).mp ?_
  rw [inner_sub_right,comp_apply,hh,sub_self]

theorem path_equal {W Z : Type} [MeasurableSpace W] [t : MeasurableSpace Z]
    {ρ : Measure W} {ξ : Measure Z} [IsProbabilityMeasure ρ] [IsProbabilityMeasure ξ]
    {π' : Ω → W} {τ' : Ω → Z} {i' : W → H} {j' : W → E} {l' : Z → E} {k' : Z → A}
    (hp : MeasurePreserving π σ μ) (ht : MeasurePreserving τ σ ν)
    (hi : MeasurePreserving i μ α) (hj : MeasurePreserving j μ β)
    (hl : MeasurePreserving l ν β) (hk : MeasurePreserving k ν δ)
    (hp' : MeasurePreserving π' σ ρ) (ht' : MeasurePreserving τ' σ ξ)
    (hi' : MeasurePreserving i' ρ δ) (hj' : MeasurePreserving j' ρ η)
    (hl' : MeasurePreserving l' ξ η) (hk' : MeasurePreserving k' ξ α)
    (he : j ∘ π = l ∘ τ) (he' : j' ∘ π' = l' ∘ τ') (ha : i ∘ π = k' ∘ τ')
    (hf : i' ∘ π' = k ∘ τ)
    (h : PreservesLaw σ μ π (n.comap τ) (b.comap j))
    (h' : PreservesLaw σ ρ π' (t.comap τ') (e.comap j')) (v : Space δ) :
    markov hi hj (markov hl hk v) = markov hk' hl' (markov hj' hi' v) := by
  have hr := congrArg (fun L => L†) (path hp' ht' hi' hj' hl' hk' he' h')
  simp only [adjoint_comp,markov_adjoint] at hr
  refine (DFunLike.congr_fun (path hp ht hi hj hl hk he h) v).trans ?_
  refine Eq.trans ?_ (DFunLike.congr_fun hr v).symm
  have ha' : lift (hi.comp hp) = lift (hk'.comp ht') :=
    ContinuousLinearMap.ext (lift_congr _ _ ha)
  have hf' : lift (hi'.comp hp') = lift (hk.comp ht) :=
    ContinuousLinearMap.ext (lift_congr _ _ hf)
  simp only [markov,ha',hf']

end Pythagorean.Cross

