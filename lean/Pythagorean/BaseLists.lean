import Pythagorean.BaseModels
import Pythagorean.Lists

/-!
# Transported lists over a base without a countability hypothesis
-/

noncomputable section

namespace Pythagorean

open Reference Transport Set MeasureTheory TopologicalSpace

variable {X V G : Type} [MeasurableSpace X] {μ : Measure X} {r : ℕ}
  {S : Action μ} {C : X → Fin r} {d : Fin r → X → ℝ}
  {W Z : MeasurableSpace V} [m : MeasurableSpace V] {ν : Measure V}
  [IsProbabilityMeasure ν] {T : Action ν} {π : V → X} {J : Joining ν}
  [CommGroup G] [MetricSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]


set_option synthInstance.maxSize 256 in
set_option maxHeartbeats 900000 in
theorem HasModels.of_base_lists {s : ℕ → ℕ}
    (hd : ∀ i, Measurable (d i)) (hn : ∀ᵐ x ∂μ, ∀ i, 0 ≤ d i x)
    (hW : W ≤ Z) (hZ : Z ≤ m)
    (hπ : MeasurePreserving π ν μ)
    (he : ∀ q, ∀ᵐ v ∂ν, π (T.T q v) = S.T q (π v))
    (hmeans : Means ν W (C ∘ π) (fun i => d i ∘ π))
    (hs : J.Supported T) (hp : J.PairBound)
    (hb : ∀ I δ, J.FirstIndependent (palette (fun i => d i ∘ π) I δ))
    (hst : J.Stable W) (hpr : Projected J (C ∘ π) Z)
    {φ ψ : ∀ i, V → Tuple (s i) G} {o : ∀ i, V → Equiv.Perm (Fin (s i))}
    (hφ : ∀ i, Measurable (φ i))
    (hψ : ∀ i, Measurable[W, inferInstance] (ψ i))
    (ho : ∀ i, Measurable (fun v j => o i v j))
    (ho' : ∀ i, Measurable[W, inferInstance] (fun v j => (o i v).symm j))
    (hl : ∀ i, Linked T (φ i) (ψ i) (o i))
    (hgen : Z ≤ W ⊔ (inferInstance : MeasurableSpace (Tuples s G)).comap
      (fun v i => φ i v)) : HasModels S C := by
  let F := fun v i => φ i v
  let p : V → Fin r → ℝ := fun v i => (ν[flag (C ∘ π) i | Z]) v
  have hm : Measurable[Z,inferInstance] p := by
    have ht (i : Fin r) : Measurable[Z,inferInstance] (ν[flag (C ∘ π) i | Z]) :=
      stronglyMeasurable_condExp.measurable
    letI : MeasurableSpace V := Z
    exact measurable_pi_lambda _ ht
  obtain ⟨c,hc,hsub⟩ := BaseCode.compact_code (z := F) (hm.mono hgen le_rfl)
  let _ : MetricSpace BaseCode.Code := metrizableSpaceMetric BaseCode.Code
  have hk : Measurable[W, inferInstance] (codes c ψ o) := by
    let _ : MeasurableSpace V := W
    exact hc.prodMk (measurable_pi_lambda _ fun i =>
      code_measurable measurable_const (hψ i) (ho' i))
  have hz : Measurable (ratios φ ψ o) :=
    measurable_pi_lambda _ fun i =>
      ratio_measurable (hφ i) ((hψ i).mono (hW.trans hZ) le_rfl) (ho i)
  have hcodes (i : ℕ) : BorelSpace (Code (s i) Unit G) := by infer_instance
  have htop (i : ℕ) : SecondCountableTopology (Code (s i) Unit G) := by infer_instance
  have : BorelSpace (∀ i, Code (s i) Unit G) := Pi.borelSpace
  have : BorelSpace (Codes s BaseCode.Code G) := Prod.borelSpace
  have hinc : (inferInstance : MeasurableSpace (BaseCode.Code × Tuples s G)).comap
      (fun v => (c v,fun i => φ i v)) ≤ (inferInstance : MeasurableSpace (Codes s BaseCode.Code G × Tuples s G)).comap
      (fun v => (codes c ψ o v, ratios φ ψ o v)) := by
    rw [assemble_eq c φ ψ o, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono continuous_assemble.measurable.comap_le
  let _ : MetricSpace (Codes s BaseCode.Code G) := metrizableSpaceMetric (Codes s BaseCode.Code G)
  let _ : MetricSpace (Tuples s G) := metrizableSpaceMetric (Tuples s G)
  refine HasModels.of_coded hd hn hW hZ hπ he hmeans hs hp hb hst hpr hk hz
    (power_lists hl) ?_
  intro i
  exact (measurable_pi_apply i).comp (hsub.mono hinc le_rfl)

end Pythagorean


