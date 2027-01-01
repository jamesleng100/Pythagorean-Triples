import Pythagorean.LabelAdvance

/-!
# The time action on a single label and its counting measure
-/

noncomputable section

namespace Pythagorean.Codes

open Components Cross MeasureTheory ProbabilityTheory Filter Sating Successive TopologicalSpace
open scoped ENNReal

variable {A : System} {P : Ultrafilter Five}

variable [Nonempty A.X]

namespace Kind

variable (k : Kind A P)

open Lines

variable {q : D} {x : A.X} {c e : Name}


namespace Advance

variable {k} (h : k.Advance q x)

include h

theorem right_inverse (h' : k.Advance q⁻¹ (A.T.T q x)) (he : k.present (A.T.T q x) e) :
    k.advance q x (k.advance q⁻¹ (A.T.T q x) e) = e := by
  have ht := h'.left_inverse (by rw [inv_inv,← A.T.mul,inv_mul_cancel,A.T.one]; exact h) he
  rwa [inv_inv,← A.T.mul,inv_mul_cancel,A.T.one] at ht

theorem corresponds (h' : k.Advance q⁻¹ (A.T.T q x)) :
    Enumeration.Corresponds k.lines k.lines x (A.T.T q x) (k.advance q x) where
  into _ he := (h.moves _ he).1
  inj c e hc he ht := by
    have hh := congrArg (k.advance q⁻¹ (A.T.T q x)) ht
    rwa [h.left_inverse h' hc,h.left_inverse h' he] at hh
  onto e he := by
    have hv := (h'.moves _ he).1
    rw [← A.T.mul,inv_mul_cancel,A.T.one] at hv
    exact ⟨_,hv,h.right_inverse h' he⟩

theorem comp {r : D} (h' : k.Advance r (A.T.T q x)) (h'' : k.Advance (r*q) x)
    (hc : k.present x c) :
    k.advance r (A.T.T q x) (k.advance q x c) = k.advance (r*q) x c := by
  obtain ⟨he,hm⟩ := h.moves c hc
  obtain ⟨hf,ht⟩ := h'.moves _ he
  obtain ⟨hg,hs⟩ := h''.moves c hc
  exact (hm.trans ht h.state_map).unique hs h''.state_map
    (by rw [A.T.mul]; exact h'.target _ hf) (h''.target _ hg)

end Advance

def time (q : D) (w : Space A) : Space A :=
  (⟨A.T.T q w.1.point⟩,k.advance q w.1.point w.2)

theorem time_meas (q : D) : Measurable (k.time q) := by
  have ha : Measurable[A.U,A.U] (A.T.T q) := A.closed.2.1 q
  have hm : Measurable[inferInstance,A.U] (fun w : Space A => w.1.point) :=
    Ground.base_meas.comp measurable_fst
  exact (Ground.wrap_base.comp (ha.comp hm)).prodMk (k.advance_meas q hm measurable_snd)

variable (hs : Cube.Structure) (hp : (P : Filter Five) ≤ five) (hc : A.Sated P)

include hs hp hc

theorem time_preserves (q : D) : MeasurePreserving (k.time q) k.ζ k.ζ := by
  have hm : Measurable (Function.uncurry (k.advance q)) :=
    k.advance_meas q (measurable_fst.mono le_rfl A.closed.1) measurable_snd
  have he : ∀ᵐ x ∂A.μ, Enumeration.Corresponds k.lines k.lines x (A.T.T q x) (k.advance q x) := by
    filter_upwards [k.advances hs hp hc q,
      (A.T.preserves q).quasiMeasurePreserving.ae (k.advances hs hp hc q⁻¹)] with x hx ht
    exact hx.corresponds ht
  have hl := Enumeration.lift_map (A.T.preserves q) hm k.line_cover k.line_cover he
  refine ⟨k.time_meas q,?_⟩
  calc
    _ = ((k.lines.lift A.μ).map (Prod.map Ground.mk id)).map (k.time q) := by
        rw [k.ground_preserving.map_eq]
    _ = _ := by
        rw [Measure.map_map (k.time_meas q) k.ground_preserving.measurable]
        exact (k.ground_preserving.comp hl).map_eq

theorem time_inverse (q : D) : ∀ᵐ w ∂k.ζ, k.time q⁻¹ (k.time q w) = w := by
  have hm : MeasurableSet {w | (k.time q⁻¹ (k.time q w)).2 = w.2} :=
    measurableSet_eq_fun ((k.time_meas q⁻¹).comp (k.time_meas q)).snd measurable_snd
  have he : ∀ᵐ w ∂k.ζ, (k.time q⁻¹ (k.time q w)).2 = w.2 := by
    rw [← k.ground_preserving.map_eq]
    refine (ae_map_iff k.ground_preserving.measurable.aemeasurable hm).mpr ?_
    refine k.lines.ae_lift (k.ground_preserving.measurable hm) ?_
    filter_upwards [k.advances hs hp hc q,
      (A.T.preserves q).quasiMeasurePreserving.ae (k.advances hs hp hc q⁻¹)] with x hx ht c hc'
    exact hx.left_inverse ht hc'
  filter_upwards [he] with w hw
  refine Prod.ext ?_ hw
  change Ground.mk (A.T.T q⁻¹ (A.T.T q w.1.point)) = w.1
  rw [← A.T.mul,inv_mul_cancel,A.T.one]

end Kind
end Pythagorean.Codes

