import Pythagorean.Models
import Pythagorean.Approximation
import Pythagorean.Transport
import Pythagorean.Weights

/-!
# From a characteristic factor to finite-colour recurrence

One compact factor may supply every tolerance in the model criterion. The
base and the compact group need not be finite-dimensional. In particular
the approximation is performed after the reference phases are formed.
-/

noncomputable section

namespace Pythagorean

open Set MeasureTheory Reference Transport Filter
open scoped ENNReal Topology

variable {X V K G : Type} [MeasurableSpace X] {μ : Measure X} {r : ℕ}
  {S : Action μ} {C : X → Fin r} {d : Fin r → X → ℝ}
  {W Z : MeasurableSpace V} [m : MeasurableSpace V] {ν : Measure V}
  [IsProbabilityMeasure ν] {T : Action ν} {π : V → X} {J : Joining ν}
  [MetricSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  [CommGroup G] [MetricSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]

theorem HasModels.of_generated
    (hd : ∀ i, Measurable (d i)) (hn : ∀ᵐ x ∂μ, ∀ i, 0 ≤ d i x)
    (hW : W ≤ Z) (hZ : Z ≤ m)
    (hπ : MeasurePreserving π ν μ)
    (he : ∀ q, ∀ᵐ v ∂ν, π (T.T q v) = S.T q (π v))
    (hmeans : Means ν W (C ∘ π) (fun i => d i ∘ π))
    (hs : J.Supported T) (hp : J.PairBound)
    (hb : ∀ I δ, J.FirstIndependent (palette (fun i => d i ∘ π) I δ))
    (hst : J.Stable W) (hpr : Projected J (C ∘ π) Z)
    {k : V → K} (hk : Measurable[W, ‹MeasurableSpace K›] k)
    {z : V → G} (hz : Measurable z)
    (hpow : ∀ n : ℕ, 0 < n → ∀ᵐ v ∂ν, z (T.T (posNat n) v) = z v ^ (n^2))
    (hgen : Z ≤ (inferInstance : MeasurableSpace (K × G)).comap (fun v => (k v,z v))) :
    HasModels S C := by
  refine ⟨d,hd,hn,fun η hη => ?_⟩
  have hk' : Measurable k := hk.mono (hW.trans hZ) le_rfl
  let p := fun i => ν[flag (C ∘ π) i | Z]
  have hmeas (i) : Measurable[(inferInstance : MeasurableSpace (K × G)).comap
      (fun v => (k v,z v)), borel ℝ] (p i) :=
    stronglyMeasurable_condExp.measurable.mono hgen le_rfl
  obtain ⟨Q,hQ,hint,herr⟩ := simultaneous_approximation (ν := ν) (hk'.prodMk hz)
    hmeas (fun _ => integrable_condExp) hη
  exact ⟨{
    V := V, W := W, Z := Z, hW := hW, hZ := hZ, ν := ν
    T := T, π := π, projection := hπ, equivariant := he, means := hmeans
    J := J, supported := hs, pair := hp, independent := hb, stable := hst, projected := hpr
    K := K, G := G, k := k, hk := hk, z := z, hz := hz, power := hpow
    Q := Q, continuous := hQ, integrable := hint, error := herr
  }⟩

/-- The uncorrected phase list is sufficient for generation. Its partner
    and inverse order belong to the base. -/
theorem HasModels.of_linked {s : ℕ}
    (hd : ∀ i, Measurable (d i)) (hn : ∀ᵐ x ∂μ, ∀ i, 0 ≤ d i x)
    (hW : W ≤ Z) (hZ : Z ≤ m)
    (hπ : MeasurePreserving π ν μ)
    (he : ∀ q, ∀ᵐ v ∂ν, π (T.T q v) = S.T q (π v))
    (hmeans : Means ν W (C ∘ π) (fun i => d i ∘ π))
    (hs : J.Supported T) (hp : J.PairBound)
    (hb : ∀ I δ, J.FirstIndependent (palette (fun i => d i ∘ π) I δ))
    (hst : J.Stable W) (hpr : Projected J (C ∘ π) Z)
    {c : V → K} (hc : Measurable[W, ‹MeasurableSpace K›] c)
    {φ ψ : V → Tuple s G} {order : V → Equiv.Perm (Fin s)}
    (hφ : Measurable φ)
    (hψ : Measurable[W, inferInstance] ψ)
    (ho : Measurable (fun v i => order v i))
    (ho' : Measurable[W, inferInstance] (fun v i => (order v).symm i))
    (hl : Linked T φ ψ order)
    (hgen : Z ≤ (inferInstance : MeasurableSpace (K × Tuple s G)).comap
      (fun v => (c v, φ v))) :
    HasModels S C := by
  have hψ' : Measurable ψ := hψ.mono (hW.trans hZ) le_rfl
  have hk : Measurable[W, inferInstance] (code c ψ order) := by
    let _ : MeasurableSpace V := W
    exact code_measurable hc hψ ho'
  let _ : MetricSpace (Code s K G) := TopologicalSpace.metrizableSpaceMetric (Code s K G)
  refine HasModels.of_generated hd hn hW hZ hπ he hmeans hs hp hb hst hpr hk
    (ratio_measurable hφ hψ' ho) hl.power (hgen.trans ?_)
  let f : V → Code s K G × Tuple s G := fun v => (code c ψ order v, ratio φ ψ order v)
  have hr : Measurable (recover (G := G) (K := K) (s := s)) :=
    continuous_recover.measurable
  have hre : (fun v => (c v,φ v)) = recover ∘ f := by
    funext v
    exact (recover_ratio c φ ψ order v).symm
  rw [hre, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono hr.comap_le

end Pythagorean

