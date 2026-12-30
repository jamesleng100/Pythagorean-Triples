import Pythagorean.Characteristic
import Pythagorean.Factor

/-!
# An implication stated entirely with prelimit weighted hypotheses

The relative mixing test concerns two ratios, the independence test has its
first coordinate in the base, and the cancellation test has unrestricted
outside coordinates. Their roles are kept separate.
-/

noncomputable section

namespace Pythagorean

open Set MeasureTheory Reference Filter TopologicalSpace Transport
open scoped ENNReal Topology

variable {X V K G ι : Type} [MeasurableSpace X] {μ : Measure X} {r : ℕ}
  {S : Action μ} {C : X → Fin r} {d : Fin r → X → ℝ}
  {W Z M : MeasurableSpace V} [m : MeasurableSpace V] {ν : Measure V}
  [IsProbabilityMeasure ν] {T : Action ν} {π : V → X} {J : Joining ν}
  {u : ι → Weights} {F : Filter ι}

/-- The averaged covariance with a first-coordinate event vanishes. -/
def FirstLimit (T : Action ν) (u : ι → Weights) (F : Filter ι) (A : Set V) : Prop :=
  ∀ B : Set V, MeasurableSet B → Tendsto (fun i =>
    ((u i).law T).real (block A B) - ν.real A * ((u i).law T).real (block univ B)) F (𝓝 0)

theorem WeightedLimit.firstIndependent [F.NeBot] (h : WeightedLimit T u F J)
    {A : Set V} (ha : MeasurableSet A) (hi : FirstLimit T u F A) : J.FirstIndependent A := by
  intro B hb
  have he := tendsto_nhds_unique ((h.real_block ha hb).sub
    (tendsto_const_nhds.mul (h.real_block MeasurableSet.univ hb))) (hi B hb)
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (by finiteness)).mp
  rw [ENNReal.toReal_mul]
  exact sub_eq_zero.mp he

variable [TopologicalSpace V] [CompactSpace V] [MetrizableSpace V] [BorelSpace V]
  [MetricSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  [CommGroup G] [MetricSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]

/-- A sufficient analytic hypothesis. Neither the limit joining nor a
    positive-probability shape is assumed. -/
theorem HasModels.of_weighted {s : ℕ} (u : ι → Weights) (U : Ultrafilter ι)
    (hd : ∀ i, Measurable (d i)) (hn : ∀ᵐ x ∂μ, ∀ i, 0 ≤ d i x)
    (hc : Measurable C) (hW : W ≤ Z) (hZ : Z ≤ m) (hM : M ≤ m)
    (hπ : MeasurePreserving π ν μ)
    (he : ∀ q, ∀ᵐ v ∂ν, π (T.T q v) = S.T q (π v))
    (hmeans : Means ν W (C ∘ π) (fun i => d i ∘ π))
    (hinv : T.Invariant W) (hmix : RatioMixing T u U W) (hp : PairLimit T u U M)
    (hb : ∀ I δ, FirstLimit T u U (palette (fun i => d i ∘ π) I δ))
    (hslot : SlotCancellation T u U Z)
    {c : V → K} (hcode : Measurable[W, ‹MeasurableSpace K›] c)
    {φ ψ : V → Tuple s G} {order : V → Equiv.Perm (Fin s)}
    (hφ : Measurable φ) (hψ : Measurable[W, inferInstance] ψ)
    (ho : Measurable (fun v i => order v i))
    (ho' : Measurable[W, inferInstance] (fun v i => (order v).symm i))
    (hl : Linked T φ ψ order)
    (hgen : Z ≤ (inferInstance : MeasurableSpace (K × Tuple s G)).comap
      (fun v => (c v, φ v))) :
    HasModels S C := by
  obtain ⟨J,hJ,hS⟩ := exists_weighted_joining T u U
  have hi (I : Set (Fin r)) (δ : ℝ) :
      J.FirstIndependent (palette (fun i => d i ∘ π) I δ) :=
    hJ.firstIndependent (measurable_palette (fun i => (hd i).comp hπ.measurable) I δ) (hb I δ)
  exact HasModels.of_linked hd hn hW hZ hπ he hmeans hS (hJ.pairBound hM hp) hi
    (hJ.stable (hW.trans hZ) hinv hmix) (hJ.projected hZ hslot (hc.comp hπ.measurable))
    hcode hφ hψ ho ho' hl hgen

end Pythagorean

