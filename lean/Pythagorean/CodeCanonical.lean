import Pythagorean.CodeLimit

/-!
# Canonical names for phases modulo almost-everywhere equality

At each accuracy choose the first approximant within tolerance.
The resulting name determines its decoded phase almost everywhere
and conversely. This construction is uniform in the probability law.
-/

noncomputable section

namespace Pythagorean.Codes

open MeasureTheory MeasurableSpace TopologicalSpace Filter Set Function Lines
open scoped Topology ENNReal ComplexConjugate

variable {X : Type} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

open ProbabilityTheory

variable {Y : Type} [MeasurableSpace Y] {μ : Measure X} [IsProbabilityMeasure μ]

def raw (c : Name) (x : X) : ℂ := decode c x

def Canonical (μ : Measure X) (c : Name) : Prop :=
  ∀ n, gap μ (raw c) (probes X (c n)) < rate n ∧
    ∀ j, gap μ (raw c) (probes X j) < rate n → c n ≤ j

theorem canonical_exists {h : X → Circle} (hh : Measurable h) (μ : Measure X)
    [IsProbabilityMeasure μ] : ∃ c, Canonical μ c ∧ decode c =ᵐ[μ] h := by
  classical
  let u := fun x => (h x:ℂ)
  have he (n : ℕ) : ∃ i, gap μ u (probes X i) < rate n :=
    probes_approx (phase_integrable hh μ) (rate_pos n)
  let c (n : ℕ) := Nat.find (he n)
  have hc : decode c =ᵐ[μ] h := decode_ae hh (fun n => Nat.find_spec (he n))
  have hr : raw c =ᵐ[μ] u := hc.mono fun _ hx => congrArg (fun z : Circle => (z:ℂ)) hx
  refine ⟨c,?_,hc⟩
  intro n
  constructor
  · rw [gap_congr hr EventuallyEq.rfl]
    exact Nat.find_spec (he n)
  intro j hj
  rw [gap_congr hr EventuallyEq.rfl] at hj
  exact Nat.find_min' (he n) hj

theorem Canonical.unique {c d : Name} (hc : Canonical μ c) (hd : Canonical μ d)
    (he : decode c =ᵐ[μ] decode d) : c = d := by
  have hr : raw c =ᵐ[μ] raw d := he.mono fun _ hx => congrArg (fun z : Circle => (z:ℂ)) hx
  funext n
  refine le_antisymm ((hc n).2 _ ?_) ((hd n).2 _ ?_)
  · rw [gap_congr hr EventuallyEq.rfl]
    exact (hd n).1
  rw [gap_congr hr.symm EventuallyEq.rfl]
  exact (hc n).1

section Measurable

theorem all_meas {ι : Type} [Countable ι] {p : Y → ι → Prop}
    (h : ∀ i, MeasurableSet {y | p y i}) : MeasurableSet {y | ∀ i, p y i} := by
  rw [setOf_forall]
  exact MeasurableSet.iInter h

theorem imp_meas {p q : Y → Prop} (hp : MeasurableSet {y | p y}) (hq : MeasurableSet {y | q y}) :
    MeasurableSet {y | p y → q y} := by
  classical
  simp only [imp_iff_not_or]
  exact hp.compl.union hq

theorem expectation {Z E : Type} [MeasurableSpace Z] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] {ν : Y → Measure Z}
    [∀ y, IsProbabilityMeasure (ν y)] (hm : Measurable ν) {f : Y → Z → E}
    (hf : Measurable (uncurry f)) : Measurable (fun y => ∫ z, f y z ∂ν y) := by
  let K : Kernel Y Z := ⟨ν,hm⟩
  letI : IsMarkovKernel K := ⟨fun y => inferInstanceAs (IsProbabilityMeasure (ν y))⟩
  exact (StronglyMeasurable.integral_kernel_prod_right (κ := K) (f := f) hf.stronglyMeasurable).measurable

theorem compose_two {L M N : Type} [MeasurableSpace L] [MeasurableSpace M] [MeasurableSpace N]
    (f : L → M → N) (hf : Measurable (fun p : L × M => f p.1 p.2)) {u : Y → L} {v : Y → M}
    (hu : Measurable u) (hv : Measurable v) : Measurable (fun y => f (u y) (v y)) :=
  hf.comp (hu.prodMk hv)

theorem phase_meas {c : Y → Name} (hc : Measurable c) :
    Measurable (fun p : Y × X => decode (c p.1) p.2) :=
  compose_two (decode (X := X)) (decode_meas X) (hc.comp measurable_fst) measurable_snd

theorem raw_meas {c : Y → Name} (hc : Measurable c) :
    Measurable (fun p : Y × X => raw (c p.1) p.2) :=
  (show Continuous (fun z : Circle => (z:ℂ)) from continuous_subtype_val).measurable.comp
    (phase_meas hc)

variable {ν : Y → Measure X} [∀ y, IsProbabilityMeasure (ν y)]
    {c : Y → Name}

theorem cost_meas (hm : Measurable ν) (hc : Measurable c) {j : Y → ℕ} (hj : Measurable j) :
    Measurable (fun y => gap (ν y) (raw (c y)) (probes X (j y))) := by
  have hp : Measurable (fun p : ℕ × X => probes X p.1 p.2) :=
    measurable_from_prod_countable_right fun i => (probes X i).continuous.measurable
  exact expectation hm (f := fun y x => ‖raw (c y) x - probes X (j y) x‖)
    ((raw_meas hc).sub (hp.comp ((hj.comp measurable_fst).prodMk measurable_snd))).norm

theorem canonical_meas (hm : Measurable ν) (hc : Measurable c) :
    MeasurableSet {y | Canonical (ν y) (c y)} := by
  unfold Canonical
  refine all_meas fun n => MeasurableSet.inter ?_ ?_
  · exact measurableSet_lt (cost_meas hm hc (hc.eval (a := n))) measurable_const
  refine all_meas fun j => imp_meas ?_ ?_
  · exact measurableSet_lt (cost_meas hm hc (j := fun _ => j) measurable_const) measurable_const
  exact measurableSet_le (hc.eval (a := n)) measurable_const

end Measurable
end Pythagorean.Codes

