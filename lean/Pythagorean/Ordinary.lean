import Pythagorean.Triangles
import Pythagorean.SquareMixing

/-!
# Ordinary mixing suffices for the weighted conditional-law step
-/

noncomputable section

namespace Pythagorean

open Set MeasureTheory Filter
open scoped Topology

variable {V ι : Type*} {W : MeasurableSpace V} [m : MeasurableSpace V]
  {ν : Measure V} [IsProbabilityMeasure ν] {S : Action ν}
  {u : ι → Weights} {F : Filter ι} {J : Joining ν}

/-- Two instances of the ordinary relative mixing estimate (M1)
    from Section 5, with indicator partners. -/
def OrdinaryMixing (S : Action ν) (W : MeasurableSpace V) : Prop :=
  letI : MeasurableSpace V := m
  ∀ f : V → ℝ, Integrable f ν → Centered ν W f → (∃ L : ℝ, ∀ᵐ v ∂ν, |f v| ≤ L) →
    ∀ A : Set V, MeasurableSet A → ∀ j : Param → ℕ, (j = Param.second ∨ j = Param.third) →
      Tendsto (area fun p => pairEnergy S A f (ratio j p) W) atTop (𝓝 0)

omit [IsProbabilityMeasure ν] in
theorem OrdinaryMixing.weighted (h : OrdinaryMixing S W) (hu : RespectsTriangles u F) :
    SquareMixing S u F W := by
  intro f hf hc hb A ha j hj
  exact hu _ (fun _ => integral_nonneg fun _ => sq_nonneg _) (h f hf hc hb A ha j hj)

theorem OrdinaryMixing.stable [F.NeBot] (h : OrdinaryMixing S W)
    (hW : W ≤ m) (hi : S.Invariant W) (hu : RespectsTriangles u F)
    (hJ : WeightedLimit S u F J) : J.Stable W :=
  hJ.stable hW hi ((h.weighted hu).ratio hW)

end Pythagorean

