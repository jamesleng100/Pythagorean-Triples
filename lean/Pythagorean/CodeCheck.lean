import Pythagorean.CodeWeak

/-!
# Measurable pair and diagonal tests on the parameter space
-/

noncomputable section

namespace Pythagorean.Codes

open MeasureTheory MeasurableSpace TopologicalSpace Filter Set Function Lines
open scoped Topology ENNReal ComplexConjugate

variable {X : Type} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

open Cross Metric
open scoped InnerProductSpace InnerProduct

variable {μ : Measure X} [IsProbabilityMeasure μ] {h g : X → Circle}

open Components ProbabilityTheory

variable [Nonempty X] {Y : Type} [MeasurableSpace Y] {ρ : Measure Y} [IsProbabilityMeasure ρ]

set_option maxHeartbeats 1200000 in
theorem check_meas {ν : Y → Measure (Three X)} [∀ y, IsProbabilityMeasure (ν y)]
    {d : Y → Position → Measure X} [∀ y i, IsProbabilityMeasure (d y i)]
    (hν : Measurable ν) (hd : ∀ i, Measurable (fun y => d y i)) (a : Components.Order)
    {F : ℕ → Y → Tuple} (hF : ∀ n, Measurable (F n))
    {U V : Y → ProbeIndex X → X → ℂ}
    (hU : ∀ j, Measurable (fun p : Y × X => U p.1 j p.2))
    (hV : ∀ j, Measurable (fun p : Y × X => V p.1 j p.2)) :
    MeasurableSet {y | check (ν y) (d y) a (fun n => F n y) (U y) (V y)} := by
  letI : Countable (Sample X) := (samples_countable X).to_subtype
  exact scalar_meas (μ := fun y => d y a.i) (hd a.i)
    (J := fun y => fresh (ν y) (d y) a (fun n => F n y)) (fresh_meas hν hd a hF)
    (v := fun y n => raw (F n y).1) (u := U) (w := V) (fun n => raw_meas (X := X) (hF n).fst) hU hV

variable (K : Kernel Y (Three X)) [IsMarkovKernel K]
  {d : Y → Position → Measure X} [∀ y i, IsProbabilityMeasure (d y i)]
  (hd : ∀ i, Measurable (fun y => d y i)) (a : Components.Order)
  {F : ℕ → Y → Tuple} (hF : ∀ n, Measurable (F n))

include hd hF

theorem two_meas :
    MeasurableSet {p : Y × Y |
      check (K p.1) (d p.1) a (fun n => F n p.1) (tests K a p.1) (tests K a p.2)} := by
  refine check_meas (ν := fun p : Y × Y => K p.1) (d := fun p => d p.1)
    (K.measurable.comp measurable_fst) (fun i => (hd i).comp measurable_fst) a
    (F := fun n p => F n p.1) (fun n => (hF n).comp measurable_fst)
    (U := fun p => tests K a p.1) (V := fun p => tests K a p.2) ?_ ?_
  · intro j
    exact (field_meas K a j).comp (measurable_fst.fst.prodMk measurable_snd)
  intro j
  exact (field_meas K a j).comp (measurable_fst.snd.prodMk measurable_snd)

theorem self_meas :
    MeasurableSet {y | check (K y) (d y) a (fun n => F n y) (tests K a y) (tests K a y)} :=
  (measurable_id.prodMk measurable_id) (two_meas K hd a hF)

end Pythagorean.Codes

