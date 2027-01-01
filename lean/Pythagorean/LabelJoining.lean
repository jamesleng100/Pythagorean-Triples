import Pythagorean.LabelMatch

/-!
# Time invariance of the counted joining on a type
-/

noncomputable section

namespace Pythagorean.Codes

open Components Cross MeasureTheory ProbabilityTheory Filter Sating Successive TopologicalSpace
open scoped ENNReal

variable {A : System} {P : Ultrafilter Five}

variable [Nonempty A.X]

namespace Kind

variable (k : Kind A P)


def liftShift (q : D) (w : Three A.X × Tuple) :=
  (shift A P q w.1,k.moving q w.1 w.2)

theorem shift_project (q : D) (i : Position) (w : Three A.X × Tuple) :
    project i (k.liftShift q w) = k.time q (project i w) := by
  simp only [project,liftShift,time,view_shift,moving_view]

variable (hs : Cube.Structure) (hp : (P : Filter Five) ≤ five) (hc : A.Sated P)

include hs

theorem shift_preserves (q : D) : MeasurePreserving (shift A P q) k.weighted k.weighted := by
  have ht := (Components.action A P).preserves q
  have he : shift A P q ⁻¹' k.event =ᵐ[(A.triple P).law] k.event :=
    invariant_ae hs (k.F.active_invariant k.τ) q
  refine ⟨ht.measurable,?_⟩
  have h : ((A.triple P).law.restrict k.event).map (shift A P q) =
      (A.triple P).law.restrict k.event := by
    rw [← Measure.restrict_congr_set he,← Measure.restrict_map ht.measurable k.event_meas,
      ht.map_eq,Measure.restrict_congr_set he]
  rw [weighted,ProbabilityTheory.cond,Measure.map_smul,h]

include hp hc

theorem shift_corresponds (q : D) :
    ∀ᵐ y ∂k.weighted, Enumeration.Corresponds k.tuples k.tuples y (shift A P q y)
      (k.moving q y) := by
  have hw := k.weighted_compatible hs hp hc
  have h₁ (l : Position) := (hw.marginal l).quasiMeasurePreserving.ae (k.advances hs hp hc q)
  have h₂ := (hw.marginal .first).quasiMeasurePreserving.ae
    ((A.T.preserves q).quasiMeasurePreserving.ae (k.advances hs hp hc q⁻¹))
  have he := equivariant (μ := (A.triple P).law) (A.Q_le P) (Q_closed A P).2.1 q
  filter_upwards [hw.regular,(k.shift_preserves hs q).quasiMeasurePreserving.ae hw.regular,
    k.weighted_ac.ae_le he,ae_all_iff.mpr h₁,h₂] with y hy hz hm ha hb
  exact moving_corresponds hy hz hm ha hb

theorem shift_labels (q : D) :
    MeasurePreserving (k.liftShift q) (k.tuples.lift k.weighted) (k.tuples.lift k.weighted) := by
  have hh : ∀ᵐ y ∂k.weighted, k.tuples.Full y :=
    (k.weighted_compatible hs hp hc).regular.mono fun _ h => h.complete
  exact Enumeration.lift_map (k.shift_preserves hs q) (k.moving_meas q)
    hh hh (k.shift_corresponds hs hp hc q)

end Kind
end Pythagorean.Codes

