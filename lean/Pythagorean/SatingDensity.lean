import Pythagorean.SatingJoin
import Pythagorean.SatingEnergy

/-!
# Determining a continuous linear map by the old tests

An adjoint vector which pairs to zero against every stage event
is centred on every layer, hence on the ambient sigma-algebra.
-/

noncomputable section

namespace Pythagorean.Sating

open Set MeasureTheory Filter Joint Spectrum Successive TopologicalSpace
open scoped InnerProductSpace

variable {X V : Type} [m : MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  {W : ℕ → MeasurableSpace X}

theorem Layers.determine (h : Layers μ W) (hgen : m ≤ ⨆ i, W i)
    (L : Lp ℝ 2 μ →L[ℝ] V)
    (ht : ∀ i E, ∀ he : MeasurableSet[W i] E, L (event μ (h.le i E he)) = 0)
    (f : Lp ℝ 2 μ) : L f = 0 := by
  have hv (v : V) : L.adjoint v = 0 := by
    let g := L.adjoint v
    have hz (i) : Centered μ (W i) (⇑g) := by
      intro E he
      rw [← event_integral (h.le i E he)]
      unfold g
      rw [ContinuousLinearMap.adjoint_inner_right,ht i E he,inner_zero_left]
    have hh := h.centered ((Lp.memLp g).integrable fact_one_le_two_ennreal.elim)
      0 (fun i _ => hz i)
    have ha : Centered μ m (⇑g) := fun E he => hh E (hgen E he)
    exact inner_self_eq_zero.mp
      (orthogonal_projection le_rfl g g ha (Lp.memLp g).aestronglyMeasurable)
  refine (inner_self_eq_zero (𝕜 := ℝ)).mp ?_
  rw [← ContinuousLinearMap.adjoint_inner_right,hv,inner_zero_right]

namespace Chain

variable {c : Chain} {ν : Measure c.Path} [IsProbabilityMeasure ν]
  (h : c.Valid ν) (hs : Cube.Structure) (P : Ultrafilter Five)

theorem Valid.test_dense (L : (h.limit hs).Space P →L[ℝ] V)
    (ht : ∀ i k, L (pull ((h.projection hs i).joining P)
      (denseSeq ((c.A i).Space P) k)) = 0)
    (f : (h.limit hs).Space P) : L f = 0 := by
  refine (h.triple_layers hs P).determine c.triple_generation L ?_ f
  rintro i _ ⟨B,hb,rfl⟩
  let p := (h.projection hs i).joining P
  have hc : IsClosed {x : (c.A i).Space P | L (pull p x) = 0} :=
    isClosed_eq (L.continuous.comp (pull p).continuous) continuous_const
  have hd : range (denseSeq ((c.A i).Space P)) ⊆ {x | L (pull p x) = 0} := by
    rintro _ ⟨k,rfl⟩
    exact ht i k
  have hz : L (pull p (event ((c.A i).triple P).law hb)) = 0 :=
    closure_minimal hd hc (denseRange_denseSeq _ _)
  rw [pull_event p hb] at hz
  exact hz

end Chain
end Pythagorean.Sating

