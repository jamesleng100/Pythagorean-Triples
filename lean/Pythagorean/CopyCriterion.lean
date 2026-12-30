import Pythagorean.CopyStable
import Pythagorean.Synchronize

/-!
# The criterion on the original extension and the ordered reference space

Construct the joining on the relative copy. The pair limit and the
independence of the first base are still inputs on this copy. The
relative mixing estimate and slot cancellation are both used downstairs.
-/

noncomputable section

namespace Pythagorean

open Set MeasureTheory Reference Transport Filter TopologicalSpace

variable {X Y R K G ι : Type} [MeasurableSpace X] {μ : Measure X} {r : ℕ}
  {S : Action μ} {C : X → Fin r} {d : Fin r → X → ℝ}
  {U Z : MeasurableSpace Y} [n : MeasurableSpace Y] {ρ : Measure Y}
  [IsProbabilityMeasure ρ] {T : Action ρ} {σ : Y → X}
  [TopologicalSpace Y] [CompactSpace Y] [MetrizableSpace Y] [BorelSpace Y]
  [StandardBorelSpace Y]
  {M : MeasurableSpace (R × Y)} [m : MeasurableSpace R] {η : Measure R}
  [IsProbabilityMeasure η] {L : Action η} {π : R → Y}
  [TopologicalSpace R] [CompactSpace R] [MetrizableSpace R] [BorelSpace R]
  [MetricSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  [CommGroup G] [MetricSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]

set_option maxHeartbeats 900000 in
theorem HasModels.of_copy {s : ℕ → ℕ} (u : ι → Weights) (P : Ultrafilter ι)
    (hd : ∀ i, Measurable (d i)) (hn : ∀ᵐ x ∂μ, ∀ i, 0 ≤ d i x)
    (hc : Measurable C) (hU : U ≤ Z) (hZ : Z ≤ n) (hM : M ≤ Prod.instMeasurableSpace)
    (hσ : MeasurePreserving σ ρ μ)
    (heσ : ∀ q, ∀ᵐ y ∂ρ, σ (T.T q y) = S.T q (σ y))
    (hmeans : Means ρ U (C ∘ σ) (fun i => d i ∘ σ))
    (p : Copy.Base η ρ π U) (hi : T.Invariant U)
    (he : ∀ q, ∀ᵐ w ∂η, π (L.T q w) = T.T q (π w))
    (hm : RatioMixing T u P U)
    (hp : PairLimit (m := Prod.instMeasurableSpace) (p.action hi he) u P M)
    (hb : ∀ I δ, FirstLimit (m := Prod.instMeasurableSpace) (p.action hi he) u P
      (palette (fun i => d i ∘ σ ∘ Prod.snd) I δ))
    (hslot : SlotCancellation T u P Z)
    {k : Y → K} (hk : Measurable[U, ‹MeasurableSpace K›] k)
    (hfull : U ≤ (inferInstance : MeasurableSpace K).comap k)
    {φ : ∀ i, Y → Tuple (s i) G} {τ : ∀ i, ℕ → Y → Equiv.Perm (Fin (s i))}
    {c : ∀ i, ℕ → Y → Tuple (s i) G}
    {o : ∀ i, R → Equiv.Perm (Fin (s i))}
    (hφ : ∀ i, Measurable (φ i)) (hl : ∀ i, SquareList T (φ i) (τ i) (c i) U)
    (ho : ∀ i, Measurable (fun w j => o i w j))
    (ho' : ∀ i, Measurable (fun w j => (o i w).symm j))
    (heq : ∀ i k, 0 < k → ∀ᵐ w ∂η, ∀ j,
      o i (L.T (posNat k) w) j = τ i k (π w) (o i w j))
    (hgen : Z ≤ U ⊔ (inferInstance : MeasurableSpace (Tuples s G)).comap
      (fun y i => φ i y)) : HasModels S C := by
  let _ : MeasurableSpace (R × Y) := Prod.instMeasurableSpace
  let _ : MetricSpace (R × K) := metrizableSpaceMetric (R × K)
  have hcode : Measurable[Copy.factor R U,inferInstance]
      (fun v : R × Y => (v.1, k v.2)) :=
    Copy.first_measurable.prodMk (hk.comp Copy.second_measurable)
  have hψ (i) : Measurable[Copy.factor R U,inferInstance] (φ i ∘ π ∘ Prod.fst) :=
    (hφ i).comp (p.proj.measurable.comp Copy.first_measurable)
  exact HasModels.of_stable_reference (T := p.action hi he) (o := fun i => o i ∘ Prod.fst)
    u P hd hn hc hU hZ (Copy.factor_le p.le) hM hσ heσ p.second
    (fun _ => Eventually.of_forall fun _ => rfl) Copy.second_measurable p.law_over_factor
    hmeans (fun _ hJ => p.stable hi he hm hJ) hp hb hslot hcode
    (Copy.code_factor hfull) hφ hψ (fun i => (ho i).comp measurable_fst)
    (fun i => (ho' i).comp Copy.first_measurable) (fun i => (hl i).linked p hi he (heq i)) hgen

end Pythagorean
