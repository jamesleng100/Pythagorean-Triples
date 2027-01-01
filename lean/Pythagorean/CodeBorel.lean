import Pythagorean.CodeLine

/-!
# Measurability of line names in varying probability laws
-/

noncomputable section

namespace Pythagorean.Codes

open MeasureTheory MeasurableSpace TopologicalSpace Filter Set Function Lines
open scoped Topology ENNReal ComplexConjugate

variable {X : Type} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

open Cross Metric
open scoped InnerProductSpace InnerProduct

variable {μ : Measure X} [IsProbabilityMeasure μ] {h g : X → Circle}

variable {Y : Type} [MeasurableSpace Y] {ν : Y → Measure X} [∀ y, IsProbabilityMeasure (ν y)]
  {c : Y → Name}

theorem some_meas {ι : Type} [Countable ι] {p : Y → ι → Prop}
    (h : ∀ i, MeasurableSet {y | p y i}) : MeasurableSet {y | ∃ i, p y i} := by
  rw [setOf_exists]
  exact MeasurableSet.iUnion h

theorem score_meas (hν : Measurable ν) (hc : Measurable c) (j : ℕ) :
    Measurable (fun y => score (ν y) (decode (c y)) j) := by
  exact expectation hν (f := fun y x => conj (probes X j x) * raw (c y) x)
    ((Complex.continuous_conj.measurable.comp ((probes X j).continuous.measurable.comp
      measurable_snd)).mul (raw_meas hc))

theorem valid_meas (hν : Measurable ν) (hc : Measurable c) :
    MeasurableSet {y | Valid (ν y) (c y)} := by
  have hm (j : ℕ) : MeasurableSet {y | score (ν y) (decode (c y)) j ≠ 0} :=
    (measurableSet_eq_fun (score_meas hν hc j) measurable_const).compl
  unfold Valid Anchor
  refine MeasurableSet.inter (canonical_meas hν hc) (some_meas fun j =>
    (hm j).inter (MeasurableSet.inter ?_ ?_))
  · exact all_meas fun i => imp_meas (hm i) (MeasurableSet.const _)
  exact measurableSet_eq_fun (score_meas hν hc j)
    (Complex.continuous_ofReal.measurable.comp (score_meas hν hc j).norm)

theorem near_meas (hν : Measurable ν) (hc : Measurable c) (j : ℕ) :
    MeasurableSet {y | Near (ν y) j (c y)} := by
  have hm : Measurable (fun y => errorSq (ν y) (decode (c y)) j) :=
    expectation hν (f := fun y x => ‖raw (c y) x - probes X j x‖ ^ 2)
      (((raw_meas hc).sub ((probes X j).continuous.measurable.comp measurable_snd)).norm.pow_const _)
  exact measurableSet_lt hm measurable_const

end Pythagorean.Codes

