import Pythagorean.CodeCanonical

/-!
# Independent points can share only countably many labels

A set of labels with a measurable equality test suffices. The
partial sections can therefore take values in an abstract type.
-/

noncomputable section

namespace Pythagorean.Codes

open MeasureTheory Filter Set

variable {X Y I : Type} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} [IsProbabilityMeasure μ] {ν : Measure Y} [IsProbabilityMeasure ν]
  {q : Y → Prop} {f : X → I} {g : Y → I}

def positiveLabels (ν : Measure Y) (q : Y → Prop) (g : Y → I) : Set I :=
  {i | 0 < ν {y | q y ∧ g y = i}}

theorem positive_labels_countable (ν : Measure Y) [IsProbabilityMeasure ν]
    (hq : MeasurableSet {y | q y}) (hg : ∀ i, MeasurableSet {y | g y = i}) :
    (positiveLabels ν q g).Countable := by
  refine Measure.countable_meas_pos_of_disjoint_iUnion
    (As := fun i => {y | q y ∧ g y = i}) (fun i => hq.inter (hg i)) ?_
  intro i j h
  exact disjoint_left.mpr fun _ hi hj => h (hi.2.symm.trans hj.2)

theorem labels_meas {S : Set I} (hs : S.Countable)
    (hf : ∀ i, MeasurableSet {x | f x = i}) : MeasurableSet {x | f x ∈ S} := by
  have he : {x | f x ∈ S} = ⋃ i ∈ S, {x | f x = i} := by ext x; simp
  rw [he]
  exact MeasurableSet.biUnion hs fun i _ => hf i

theorem equal_labels_positive (hf : ∀ i, MeasurableSet {x | f x = i})
    (hq : MeasurableSet {y | q y}) (hg : ∀ i, MeasurableSet {y | g y = i})
    (he : MeasurableSet {p : X × Y | f p.1 = g p.2}) :
    ∀ᵐ p ∂μ.prod ν, q p.2 → f p.1 = g p.2 → f p.1 ∈ positiveLabels ν q g := by
  have hm : MeasurableSet {p : X × Y | q p.2 → f p.1 = g p.2 → f p.1 ∈ positiveLabels ν q g} :=
    imp_meas (measurable_snd hq) (imp_meas he (measurable_fst
      (labels_meas (positive_labels_countable ν hq hg) hf)))
  refine (Measure.ae_prod_iff_ae_ae hm).mpr (Eventually.of_forall fun x => ?_)
  by_cases h : f x ∈ positiveLabels ν q g
  · exact Eventually.of_forall fun _ _ _ => h
  have hz : ν {y | q y ∧ g y = f x} = 0 := nonpos_iff_eq_zero.mp (not_lt.mp h)
  have hx : ∀ᵐ y ∂ν, ¬ (q y ∧ g y = f x) := by
    simpa only [ae_iff,not_not] using hz
  exact hx.mono fun _ hy hq he => (hy ⟨hq,he.symm⟩).elim

end Pythagorean.Codes

