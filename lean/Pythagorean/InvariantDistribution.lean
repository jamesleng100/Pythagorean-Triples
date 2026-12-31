import Pythagorean.CompactTest
import Pythagorean.Ergodic
import Pythagorean.ShapeDistribution

/-!
# Positive mass in compact images, uniformly over homomorphisms
-/

noncomputable section

namespace Pythagorean.CompactTest

open MeasureTheory Filter Set TopologicalSpace Invariant
open scoped Topology BoundedContinuousFunction

variable {G ι : Type} [CommGroup G] [TopologicalSpace G] [MetrizableSpace G] [CompactSpace G]
  [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
  {u : ι → Weights} {P : Ultrafilter ι} {r : Param → D} {E : Set Param}

theorem invariant (h : CompactTest u P r) (η : D →* G) :
    ∃ μ : ProbabilityMeasure G, Tendsto (fun i => (u i).distribution (η ∘ r)) P (𝓝 μ) ∧
      ∀ q : D, MeasurePreserving (fun x => η q * x) (μ : Measure G) μ := by
  obtain ⟨μ,_,hh⟩ := isCompact_univ.ultrafilter_le_nhds
    (P.map fun i => (u i).distribution (η ∘ r)) (by simp)
  have ht : Tendsto (fun i => (u i).distribution (η ∘ r)) P (𝓝 μ) := hh
  refine ⟨μ,ht,fun q => ?_⟩
  have hc : Continuous (fun x => η q * x) := continuous_const.mul continuous_id
  have he : push hc μ = μ := by
    apply coordinates_injective
    funext f
    change test f (push hc μ) = test f μ
    rw [test_push]
    let g := f.compContinuous ⟨_,hc⟩
    have hl (k : G →ᵇ ℝ) : Tendsto (fun i => (u i).mean (fun p => k (η (r p)))) P
        (𝓝 (test k μ)) :=
      (((ProbabilityMeasure.continuous_integral_boundedContinuousFunction k).tendsto μ).comp
        ht).congr' (Eventually.of_forall fun i => (u i).distribution_test (η ∘ r) k)
    have hj := (h η f f.continuous q).congr' (Eventually.of_forall fun i =>
      (u i).mean_sub (fun p => f (η (r p))) (fun p => g (η (r p))))
    exact (sub_eq_zero.mp (tendsto_nhds_unique ((hl f).sub (hl g)) hj)).symm
  exact ⟨hc.measurable,congrArg (fun ν : ProbabilityMeasure G => (ν : Measure G)) he⟩

theorem closed (h : CompactTest u P r) (he : ¬ Rare u P E) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {X : Type} [CommGroup X] [TopologicalSpace X] [MetrizableSpace X]
      [CompactSpace X] [IsTopologicalGroup X] [MeasurableSpace X] [BorelSpace X] (η : D →* X),
      ∃ μ : ProbabilityMeasure X, (∀ q : D, MeasurePreserving (fun x => η q * x) (μ : Measure X) μ)
        ∧ ∀ C : Set X, IsClosed C → E ⊆ (η ∘ r) ⁻¹' C → ε ≤ (μ : Measure X).real C := by
  obtain ⟨ε,hε,hl⟩ := Recovery.not_rare_lower he
  refine ⟨ε,hε,?_⟩
  intro X _ _ _ _ _ _ _ η
  obtain ⟨μ,ht,hμ⟩ := h.invariant η
  exact ⟨μ,hμ,fun _ hc hs => Weights.closed_probability ht hc hl hs⟩

end Pythagorean.CompactTest
