import Pythagorean.Factor

/-!
# Countably many transported finite lists

A countable product of the reference ratios is a compact metrizable group.
All ordering and common-base data appear in the compact base code. Passing
to a countable product is legitimate since each list has a finite index set.
-/

noncomputable section

namespace Pythagorean.Transport

open Set MeasureTheory TopologicalSpace Filter

abbrev Tuples (s : ℕ → ℕ) (G : Type) := ∀ i, Tuple (s i) G
abbrev Codes (s : ℕ → ℕ) (K G : Type) := K × ∀ i, Code (s i) Unit G

variable {V K G : Type} {s : ℕ → ℕ}

def ratios [CommGroup G] (φ ψ : ∀ i, V → Tuple (s i) G)
    (o : ∀ i, V → Equiv.Perm (Fin (s i))) (v : V) : Tuples s G :=
  fun i => ratio (φ i) (ψ i) (o i) v

def codes (c : V → K) (ψ : ∀ i, V → Tuple (s i) G)
    (o : ∀ i, V → Equiv.Perm (Fin (s i))) (v : V) : Codes s K G :=
  (c v, fun i => code (fun _ => ()) (ψ i) (o i) v)

def assemble [CommGroup G] (a : Codes s K G × Tuples s G) : K × Tuples s G :=
  (a.1.1, fun i => (recover (a.1.2 i, a.2 i)).2)

theorem continuous_assemble [TopologicalSpace K] [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] : Continuous (assemble (s := s) (K := K) (G := G)) := by
  apply Continuous.prodMk continuous_fst.fst
  apply continuous_pi
  intro i
  exact (continuous_recover.comp (((continuous_apply i).comp continuous_fst.snd).prodMk
    ((continuous_apply i).comp continuous_snd))).snd

theorem assemble_eq [CommGroup G] (c : V → K) (φ ψ : ∀ i, V → Tuple (s i) G)
    (o : ∀ i, V → Equiv.Perm (Fin (s i))) :
    (fun v => (c v, fun i => φ i v)) =
      assemble ∘ (fun v => (codes c ψ o v, ratios φ ψ o v)) := by
  funext v
  apply Prod.ext
  · rfl
  · funext i
    exact (congrArg Prod.snd (recover_ratio (fun _ => ()) (φ i) (ψ i) (o i) v)).symm

theorem power_lists [CommGroup G] [MeasurableSpace V] {ν : Measure V} {S : Action ν}
    {φ ψ : ∀ i, V → Tuple (s i) G} {o : ∀ i, V → Equiv.Perm (Fin (s i))}
    (h : ∀ i, Linked S (φ i) (ψ i) (o i)) (n : ℕ) (hn : 0 < n) :
    ∀ᵐ v ∂ν, ratios φ ψ o (S.T (posNat n) v) = (ratios φ ψ o v)^(n^2) := by
  have h' : ∀ᵐ v ∂ν, ∀ i, ratio (φ i) (ψ i) (o i) (S.T (posNat n) v) =
      (ratio (φ i) (ψ i) (o i) v)^(n^2) :=
    ae_all_iff.mpr fun i => (h i).power n hn
  exact h'.mono fun v hv => funext hv

end Pythagorean.Transport

namespace Pythagorean

open Reference Transport Set MeasureTheory TopologicalSpace

variable {X V K G : Type} [MeasurableSpace X] {μ : Measure X} {r : ℕ}
  {S : Action μ} {C : X → Fin r} {d : Fin r → X → ℝ}
  {W Z : MeasurableSpace V} [m : MeasurableSpace V] {ν : Measure V}
  [IsProbabilityMeasure ν] {T : Action ν} {π : V → X} {J : Joining ν}
  [MetricSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  [CommGroup G] [MetricSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]


set_option synthInstance.maxSize 256 in
theorem HasModels.of_lists {s : ℕ → ℕ}
    (hd : ∀ i, Measurable (d i)) (hn : ∀ᵐ x ∂μ, ∀ i, 0 ≤ d i x)
    (hW : W ≤ Z) (hZ : Z ≤ m)
    (hπ : MeasurePreserving π ν μ)
    (he : ∀ q, ∀ᵐ v ∂ν, π (T.T q v) = S.T q (π v))
    (hmeans : Means ν W (C ∘ π) (fun i => d i ∘ π))
    (hs : J.Supported T) (hp : J.PairBound)
    (hb : ∀ I δ, J.FirstIndependent (palette (fun i => d i ∘ π) I δ))
    (hst : J.Stable W) (hpr : Projected J (C ∘ π) Z)
    {c : V → K} (hc : Measurable[W, ‹MeasurableSpace K›] c)
    {φ ψ : ∀ i, V → Tuple (s i) G} {o : ∀ i, V → Equiv.Perm (Fin (s i))}
    (hφ : ∀ i, Measurable (φ i))
    (hψ : ∀ i, Measurable[W, inferInstance] (ψ i))
    (ho : ∀ i, Measurable (fun v j => o i v j))
    (ho' : ∀ i, Measurable[W, inferInstance] (fun v j => (o i v).symm j))
    (hl : ∀ i, Linked T (φ i) (ψ i) (o i))
    (hgen : Z ≤ (inferInstance : MeasurableSpace (K × Tuples s G)).comap
      (fun v => (c v, fun i => φ i v))) : HasModels S C := by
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
  have : BorelSpace (Codes s K G) := Prod.borelSpace
  have hsub : Z ≤ (inferInstance : MeasurableSpace (Codes s K G × Tuples s G)).comap
      (fun v => (codes c ψ o v, ratios φ ψ o v)) := by
    refine hgen.trans ?_
    rw [assemble_eq c φ ψ o, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono continuous_assemble.measurable.comap_le
  let _ : MetricSpace (Codes s K G) := metrizableSpaceMetric (Codes s K G)
  let _ : MetricSpace (Tuples s G) := metrizableSpaceMetric (Tuples s G)
  exact HasModels.of_generated hd hn hW hZ hπ he hmeans hs hp hb hst hpr hk hz
    (power_lists hl) hsub

end Pythagorean

