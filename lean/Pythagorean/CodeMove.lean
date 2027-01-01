import Pythagorean.CodeJoining

/-!
# Moving a normalized name with the ambient time action

The relation is forward transport. Its definition as a flat
quotient makes it Borel, and its inverse is pullback.
-/

noncomputable section

namespace Pythagorean.Codes

open Components Cross MeasureTheory ProbabilityTheory Filter Sating Successive TopologicalSpace
open scoped ENNReal

variable {A : System} {P : Ultrafilter Five}

open Lines

def Moved (A : System) (q : D) (x : A.X) (c e : Name) : Prop :=
  Flat (state A x) (fun v => decode e (A.T.T q v) / decode c v)

variable {q r : D} {x : A.X} {c e f : Name}

theorem moved_meas (q : D) {Y : Type} [MeasurableSpace Y] {u : Y → A.X} {b g : Y → Name}
    (hu : Measurable u) (hb : Measurable b) (hg : Measurable g) :
    MeasurableSet {y | Moved A q (u y) (b y) (g y)} := by
  refine flat_meas (ν := fun y => state A (u y)) ((state A).measurable.comp hu)
    (f := fun y v => decode (g y) (A.T.T q v) / decode (b y) v) ?_
  exact (compose_two (decode (X := A.X)) (decode_meas A.X) (hg.comp measurable_fst)
    ((A.T.preserves q).measurable.comp measurable_snd)).div
      (compose_two (decode (X := A.X)) (decode_meas A.X) (hb.comp measurable_fst) measurable_snd)

theorem move_exists (hx : MeasurePreserving (A.T.T q) (state A x) (state A (A.T.T q x)))
    (c : Name) : ∃ e, Valid (state A (A.T.T q x)) e ∧ Moved A q x c e := by
  have hm : Measurable (fun v => decode c (A.T.T q⁻¹ v)) :=
    (decode_single c).comp (A.T.preserves q⁻¹).measurable
  obtain ⟨e,he,ht⟩ := name_line (state A (A.T.T q x)) hm
  obtain ⟨z,hz⟩ := (multiple_iff (decode_single e) hm).mp ht
  refine ⟨e,he,z,?_⟩
  filter_upwards [hx.quasiMeasurePreserving.ae hz] with v hv
  rwa [← A.T.mul,inv_mul_cancel,A.T.one] at hv

theorem Moved.multiple (h : Moved A q x c e) :
    UnitMultiple (circ (state A x) ((decode_single e).comp (A.T.preserves q).measurable))
      (vector (state A x) c) :=
  (multiple_iff _ _).mpr h

theorem Moved.unique (h : Moved A q x c e) (h' : Moved A q x c f)
    (hx : MeasurePreserving (A.T.T q) (state A x) (state A (A.T.T q x)))
    (he : Valid (state A (A.T.T q x)) e) (hf : Valid (state A (A.T.T q x)) f) : e = f := by
  apply he.unique hf
  apply (multiple_iff (decode_single e) (decode_single f)).mpr
  obtain ⟨z,hz⟩ := (multiple_iff _ _).mp (h.multiple.trans h'.multiple.symm)
  exact ⟨z,transfer_ae hx hz⟩

theorem Moved.symm (h : Moved A q x c e)
    (hx : MeasurePreserving (A.T.T q) (state A x) (state A (A.T.T q x))) :
    Moved A q⁻¹ (A.T.T q x) e c := by
  obtain ⟨z,hz⟩ := h
  refine ⟨z⁻¹,transfer_ae hx ?_⟩
  filter_upwards [hz] with v hv
  rw [← A.T.mul,inv_mul_cancel,A.T.one,← hv,inv_div]

theorem Moved.trans (h : Moved A q x c e) (h' : Moved A r (A.T.T q x) e f)
    (hx : MeasurePreserving (A.T.T q) (state A x) (state A (A.T.T q x))) :
    Moved A (r*q) x c f := by
  obtain ⟨z,hz⟩ := h
  obtain ⟨w,hw⟩ := h'
  refine ⟨w*z,?_⟩
  filter_upwards [hz,hx.quasiMeasurePreserving.ae hw] with v hv hv'
  rw [A.T.mul,← hv,← hv',div_mul_div_cancel]

theorem move_id (A : System) (x : A.X) (c : Name) : Moved A 1 x c c := by
  exact ⟨1,Eventually.of_forall fun v => by simp only [A.T.one,div_self']⟩

end Pythagorean.Codes

