import Pythagorean.CrossSingle

/-!
# The first two columns remain independent given the parameter of one row
-/

noncomputable section

namespace Pythagorean.Components.Good

open Filter MeasureTheory MeasurableSpace Relative Sating Successive

variable {A : System} {P : Ultrafilter Five} {x : Three A.X} (h : Good A P x)

theorem pair_law (hs : Cube.Structure) (hp : (P : Filter Five) ≤ five)
    (hsat : A.Sated P) (i : Position) :
    PreservesLaw h.matrixLaw h.system.μ left
      (joint (rowBase A P i) Prod.instMeasurableSpace mid) (A.U.comap i.view) := by
  have hr := posterior_one (across_le .first .second) (across_le .first .second)
    (axis_le i) ((h.project i).joining P) (h.raw_columns hsat i .first .second)
    (h.first_columns hs hp)
    (Measurable.of_comap_le le_sup_left) (Measurable.of_comap_le le_sup_right)
    (cell_comap i .first .second).le
  have hl : joint (rowBase A P i) Prod.instMeasurableSpace mid ≤
      joint (alongRow A.X i) Prod.instMeasurableSpace mid := by
    let M := joint (alongRow A.X i) Prod.instMeasurableSpace mid
    have hw : rowBase A P i ≤ M := (comap_mono (A.Q_le P)).trans (base_le _ _ _)
    exact joint_le (m := M) hw le_rfl (measurable_proj _ _ _)
  exact weaken A.closed.1 (Position.first.marginal (h.system.triple P)) (h.marginal i)
    (hr.restrict_base hl)
    (h.state_after_other hs hp hsat i (by decide : Position.first ≠ Position.second))

theorem double_posterior (hs : Cube.Structure) (hp : (P : Filter Five) ≤ five)
    (hsat : A.Sated P) (i : Position) :
    ∀ᵐ t ∂h.matrixLaw, MeasurePreserving (fun y => (left y,mid y))
      (conditional h.matrixLaw (rowBase_le A P i) t)
      ((conditional h.system.μ ((comap_mono A.closed.1).trans (axis_le i)) (left t)).prod
        (conditional h.system.μ ((comap_mono A.closed.1).trans (axis_le i)) (mid t))) :=
  product_over_base (rowBase_le A P i) ((comap_mono A.closed.1).trans (axis_le i))
    ((comap_mono A.closed.1).trans (axis_le i)) (Position.first.marginal (h.system.triple P))
    (Position.second.marginal (h.system.triple P)) (cell_meas A P i .first) (cell_meas A P i .second)
    (h.pair_law hs hp hsat i) (h.single_law hs hp hsat i .second)

end Pythagorean.Components.Good

