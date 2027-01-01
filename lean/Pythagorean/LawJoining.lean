import Pythagorean.LawBoxes
import Pythagorean.LawSixMixing
import Pythagorean.LawStability

/-!
# Pairwise conditional independence on the enlarged base

For an ordered pair i,j we reveal all three base coordinates and
the entire coordinate j. The conditional law at i is still the law
given its own base. This remains true on the least closed enlargement.
-/

noncomputable section

namespace Pythagorean.WeightedLimit

open MeasureTheory Set Filter Joint Relative Sieve Successive
open scoped Topology

variable {X : Type} {U : MeasurableSpace X} [m : MeasurableSpace X] [StandardBorelSpace X]
  {μ : Measure X} [IsProbabilityMeasure μ] {T : Action μ} {J : Joining μ}
  {F : Filter Five} [F.NeBot] {i j : Position}

theorem coordinate_law (h : WeightedLimit T weights F J) (hp : F ≤ five)
    (hs : Cube.Structure) (hu : Family.ClosedFactor T secondFamily U) (hij : i ≠ j) :
    PreservesLaw J.law μ i.view (joint (boxSpace U) m j.view) U := by
  intro f hf hz
  refine centered_boxes hu.1 j ((i.marginal J).integrable_comp_of_integrable hf) ?_
  intro A B C E ha hb hc he
  refine tendsto_nhds_unique (i.integral_limit j h (hu.1 _ ha) (hu.1 _ hb) (hu.1 _ hc) he hf) ?_
  refine squeeze_zero_norm (fun k => ?_) ((hs.six_mixing hu hf hz he hij).mono_left hp)
  rw [Real.norm_eq_abs]
  exact ((weights k).abs_mean _).trans
    ((weights k).mean_mono (i.bound j hu.1 hu.2.1 ha hb hc he hf))

abbrev enlarged (h : WeightedLimit T weights F J) (U : MeasurableSpace X) :=
  letI : MeasurableSpace X := m
  Family.above h.action secondFamily (boxSpace U)

theorem coordinate_enlarged (h : WeightedLimit T weights F J) (hp : F ≤ five)
    (hs : Cube.Structure) (hu : Family.ClosedFactor T secondFamily U) (hij : i ≠ j) :
    PreservesLaw J.law μ i.view (joint (h.enlarged U) m j.view) U :=
  (h.coordinate_law hp hs hu hij).enlarge_joint (R := T) hu
    (second_scalar hs.scalar_cancellation) (i.marginal J)
    (fun q => Eventually.of_forall (i.equivariant h q))
    (box_le hu.1) (box_invariant h hu.2.1) (j.marginal J).measurable (j.equivariant h)

theorem pair_enlarged (h : WeightedLimit T weights F J) (hp : F ≤ five)
    (hs : Cube.Structure) (hu : Family.ClosedFactor T secondFamily U) (hij : i ≠ j)
    {f : X → ℝ} (hf : Integrable f μ) :
    (μ[f | U]) ∘ i.view =ᵐ[J.law] J.law[f ∘ i.view | joint (h.enlarged U) m j.view] := by
  let W := joint (h.enlarged U) m j.view
  let _ : MeasurableSpace (Three X) := Prod.instMeasurableSpace
  have hw : W ≤ Prod.instMeasurableSpace :=
    joint_le (Family.over_closed (box_le hu.1) h.action secondFamily).1 le_rfl
      (j.marginal J).measurable
  have hm : Measurable[W,U] i.view :=
    (view_boxes U i).mono (Family.le_over.trans (base_le _ _ _)) le_rfl
  have hl := h.coordinate_enlarged hp hs hu hij
  have ha := (i.marginal J).integrable_comp_of_integrable hf
  have hb : Integrable ((μ[f | U]) ∘ i.view) J.law :=
    (i.marginal J).integrable_comp_of_integrable integrable_condExp
  apply ae_eq_condExp_of_forall_setIntegral_eq hw ha (fun _ _ _ => hb.integrableOn)
  · intro A hA _
    have hz : Centered μ U (f - μ[f | U]) := by
      intro B hB
      rw [integral_sub' hf.integrableOn integrable_condExp.integrableOn,
        setIntegral_condExp hu.1 hf hB,sub_self]
    have he := hl _ (hf.sub integrable_condExp) hz A hA
    change (∫ t in A, ((f ∘ i.view) - ((μ[f | U]) ∘ i.view)) t ∂J.law) = 0 at he
    rw [integral_sub' ha.integrableOn hb.integrableOn] at he
    exact (sub_eq_zero.mp he).symm
  exact (stronglyMeasurable_condExp.comp_measurable hm).aestronglyMeasurable

end Pythagorean.WeightedLimit

