import Pythagorean.JointConditionalVector
import Pythagorean.JointRectangle

/-!
# The part of a centred event seen from the opposite pair is diffuse

The system of the threefold joining can be any extension of the
ergodic system carrying the event. No ergodicity of that extension or
of the joining is required.
-/

noncomputable section

namespace Pythagorean.WeightedLimit

open Filter MeasureTheory Set Sieve Successive Spectrum Joint
open scoped Topology InnerProductSpace

variable {X V : Type} [MeasurableSpace X] [MeasurableSpace V]
  {μ : Measure X} {ν : Measure V} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {S : Action μ} {T : Action ν} {J : Joining ν} {F : Filter Five} [F.NeBot]
  (h : WeightedLimit T weights F J)

theorem inverse_pair : h.action.Invariant J.pairSpace := by
  rintro q _ ⟨E,he,rfl⟩
  exact ⟨_,(h.pairAction.preserves q).measurable he,rfl⟩

theorem diffuse_centre (hp : F ≤ five) (hs : Cube.Structure)
    {v : Lp ℝ 2 ν} (hv : Tendsto (fun i => T.koopman.avg (weights i) legOne v) five (𝓝 0)) :
    h.action.koopman.DiffuseAlong weights five legTwo
      (project J.pairSpace_le (pull J.fst v)) := by
  have hc (q) : pull J.fst (T.koopman.T q v) =
      h.action.koopman.T q (pull J.fst v) :=
    pull_action J.fst (fun _ => Eventually.of_forall fun _ => rfl) q v
  refine twisted_transfer (S := T.koopman) (v := v)
    (second_scalar hs.scalar_cancellation) (pull J.fst) ?_ ?_
  · intro q
    rw [hc]
    exact project_correlation J.pairSpace_le _ h.inverse_pair q
  intro γ u hu
  exact orthogonal_projection J.pairSpace_le _ _ (h.left_centred hp hs hv hu)
    (project_measurable _ _)

theorem diffuse_base (hp : F ≤ five) (hs : Cube.Structure)
    (he : Invariant.JointlyErgodic S.T μ) {π : V → X} (hm : MeasurePreserving π ν μ)
    (hq : ∀ q, ∀ᵐ v ∂ν, π (T.T q v) = S.T q (π v))
    {A : Set X} (ha : MeasurableSet A) :
    h.action.koopman.DiffuseAlong weights five legTwo
      (project J.pairSpace_le (centre J.law (J.fst.measurable (hm.measurable ha)))) := by
  rw [← pull_centre J.fst (hm.measurable ha),← pull_centre hm ha]
  exact h.diffuse_centre hp hs (pull_mean hm hq (ergodic_mean (first_haar hs) he ha))

end Pythagorean.WeightedLimit

