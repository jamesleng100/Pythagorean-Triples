import Pythagorean.Factor
import Pythagorean.BaseCode

/-!
# A code for the projected functions is sufficient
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

theorem HasModels.of_coded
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
    (hgen : ∀ i, Measurable[(inferInstance : MeasurableSpace (K × G)).comap
      (fun v => (k v,z v)), borel ℝ] (ν[flag (C ∘ π) i | Z])) :
    HasModels S C := by
  refine ⟨d,hd,hn,fun η hη => ?_⟩
  have hk' : Measurable k := hk.mono (hW.trans hZ) le_rfl
  let p := fun i => ν[flag (C ∘ π) i | Z]
  have hmeas (i) : Measurable[(inferInstance : MeasurableSpace (K × G)).comap
      (fun v => (k v,z v)), borel ℝ] (p i) :=
    hgen i
  obtain ⟨Q,hQ,hint,herr⟩ := simultaneous_approximation (ν := ν) (hk'.prodMk hz)
    hmeas (fun _ => integrable_condExp) hη
  exact ⟨{
    V := V, W := W, Z := Z, hW := hW, hZ := hZ, ν := ν
    T := T, π := π, projection := hπ, equivariant := he, means := hmeans
    J := J, supported := hs, pair := hp, independent := hb, stable := hst, projected := hpr
    K := K, G := G, k := k, hk := hk, z := z, hz := hz, power := hpow
    Q := Q, continuous := hQ, integrable := hint, error := herr
  }⟩

end Pythagorean

