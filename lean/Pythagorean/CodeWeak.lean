import Pythagorean.CodeStation

/-!
# The weak identities at a crossing and their diagonal consequence

Here all functions and the measure used in each scalar product
are explicit. This permits substitution of equal conditional laws.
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

def Reps (π₀ : Measure (Three X)) (b : Position → Measure X) (a : Components.Order)
    (U : ProbeIndex X → X → ℂ) : Prop :=
  ∀ [h : IsProbabilityMeasure π₀] [h' : ∀ i, IsProbabilityMeasure (b i)]
    (p : Pairs π₀ b) (j : ProbeIndex X), ⇑(generators p a j) =ᵐ[b a.i] U j

theorem at_field (K : Kernel Y (Three X)) [IsMarkovKernel K] (a : Components.Order)
    (y : Y) (b : Position → Measure X) : Reps (K y) b a (tests K a y) := by
  intro _ _ p j
  exact field_at K p a j

def check (π₀ : Measure (Three X)) (b : Position → Measure X) (a : Components.Order)
    (F : ℕ → Tuple) (U V : ProbeIndex X → X → ℂ) : Prop :=
  Scalar (b a.i) (fresh π₀ b a F) (fun n => raw (F n).1) U V

section Square

variable {σ : Measure (Three (Three X))} {r c : Position → Measure (Three X)}
  {b : Position → Position → Measure X} [IsProbabilityMeasure σ]
  [∀ i, IsProbabilityMeasure (r i)] [∀ i, IsProbabilityMeasure (c i)]
  [∀ i k, IsProbabilityMeasure (b i k)]

set_option maxHeartbeats 800000 in
theorem at_square (s : Crossing σ r c b) (a d : Components.Order)
    {F : ℕ → Tuple} {U V : ProbeIndex X → X → ℂ}
    (hF : ∀ t, Legal (r a.i) (b a.i) d t → ∃ n, F n = t)
    (hU : Reps (r a.i) (b a.i) d U) (hV : Reps (c d.i) (fun i => b i d.i) a V) :
    check (r a.i) (b a.i) d F U V := by
  have p := s.row_pairs a.i
  have q := s.col_pairs d.i
  let J := fresh (r a.i) (b a.i) d F
  let e := fun n => vector (b a.i d.i) (F n).1
  have hr : Scalar (b a.i d.i) J (fun n => raw (F n).1) U V ↔
      ScalarTest J e (generators p d) (generators q a) :=
    scalar_iff (v := e) (u := generators p d) (w := generators q a)
      (g := fun n => raw (F n).1) (f := U) (k := V)
      (fun n => vector_ae (b a.i d.i) (F n).1) (hU p) (hV q) J
  refine hr.mpr ?_
  refine (residual_test (J := J) (e := e) (u := generators p d) (w := generators q a)
    (active_filled p d) (active_filled q a)
    (fresh_orthonormal p d F) (fun n hn => fresh_active p d (F := F) (n := n) hn)).mp ?_
  intro w hw hz
  exact orphan s a d hw fun _ _ _ e => fresh_orthogonal p hF hz e

end Square

set_option maxHeartbeats 800000 in
theorem total_of_scalar {π₀ : Measure (Three X)} [IsProbabilityMeasure π₀]
    {d : Position → Measure X} [∀ i, IsProbabilityMeasure (d i)] (p : Pairs π₀ d)
    (a : Components.Order) {F : ℕ → Tuple} {U : ProbeIndex X → X → ℂ}
    (hU : Reps π₀ d a U) (h : check π₀ d a F U U)
    {w : Space (d a.i)} (hw : w ∈ tested π₀ d a)
    (hz : ∀ f : X → Circle, ∀ e : Exact π₀ a f, ⟪circ (d a.i) e.meas,w⟫_ℂ = 0) : w = 0 := by
  let J := fresh π₀ d a F
  let e := fun n => vector (d a.i) (F n).1
  have ht : ScalarTest J e (generators p a) (generators p a) :=
    (scalar_iff (v := e) (u := generators p a) (w := generators p a)
      (g := fun n => raw (F n).1) (f := U) (k := U)
      (fun n => vector_ae (d a.i) (F n).1) (hU p) (hU p) J).mp h
  exact scalar_total (J := J) (e := e) (u := generators p a) (active_filled p a)
    (fresh_orthonormal p a F) (fun n hn => fresh_active p a (F := F) (n := n) hn)
    ht hw fun n hn => hz _ hn.1.matched.exact_first

end Pythagorean.Codes

