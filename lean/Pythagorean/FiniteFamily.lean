import Pythagorean.StationarySize

/-!
# Turning injections of finite label sets into a rational action

The label action is normalized in the forward direction. In the
application it sends w to q² h(q,y)⁻¹ w. Only the positive integers
are assumed to preserve the integral labels.
-/

noncomputable section

namespace Pythagorean.Labels

open Set MeasureTheory Filter

variable {Y E : Type} {U : MeasurableSpace Y} [m : MeasurableSpace Y] [b : MeasurableSpace E]
  {μ : Measure Y} {T : Action μ} {a : D → Y → Equiv.Perm E} {I : Y → Finset E}

/-- Pointwise measurability in the label and a cocycle identity modulo null sets. -/
structure Transport (T : Action μ) (a : D → Y → Equiv.Perm E)
    (U : MeasurableSpace Y) : Prop where
  measurable : ∀ q e, Measurable[U,b] (fun y => a q y e)
  identity : letI : MeasurableSpace Y := m
             ∀ᵐ y ∂μ, ∀ e, a 1 y e = e
  compose : letI : MeasurableSpace Y := m
            ∀ q r, ∀ᵐ y ∂μ, ∀ e, a (q*r) y e = a q (T.T r y) (a r y e)

structure Family (T : Action μ) (a : D → Y → Equiv.Perm E) (I : Y → Finset E)
    (U : MeasurableSpace Y) : Prop where
  transport : letI : MeasurableSpace Y := m
              Transport T a U
  measurable : Measurable[U,inferInstance] I
  integral : letI : MeasurableSpace Y := m
             ∀ k : ℕ, 0 < k → ∀ᵐ y ∂μ, ∀ e ∈ I y, a (posNat k) y e ∈ I (T.T (posNat k) y)

variable [Countable E] [IsProbabilityMeasure μ]

omit [Countable E] [IsProbabilityMeasure μ] in
theorem Family.subset (h : Family T a I U) {k : ℕ} (hk : 0 < k) :
    ∀ᵐ y ∂μ, (I y).map (a (posNat k) y).toEmbedding ⊆ I (T.T (posNat k) y) := by
  filter_upwards [h.integral k hk] with y hy z hz
  obtain ⟨e,he,rfl⟩ := Finset.mem_map.mp hz
  exact hy _ he

omit [Countable E] [IsProbabilityMeasure μ] in
theorem Family.monotone (h : Family T a I U) (k : ℕ) (hk : 0 < k) :
    ∀ᵐ y ∂μ, (I y).card ≤ (I (T.T (posNat k) y)).card := by
  filter_upwards [h.subset hk] with y hy
  simpa only [Finset.card_map] using Finset.card_le_card hy

omit [IsProbabilityMeasure μ] in
theorem Family.size_measurable (h : Family T a I U) (hu : U ≤ m) :
    Measurable (fun y => (I y).card) :=
  (measurable_of_countable Finset.card).comp (h.measurable.mono hu le_rfl)

theorem Family.size (h : Family T a I U) (hu : U ≤ m)
    (he : Invariant.JointlyErgodic T.T μ) : ∃ s : ℕ, ∀ᵐ y ∂μ, (I y).card = s :=
  Action.constant_size he (h.size_measurable hu) h.monotone

theorem Family.integer (h : Family T a I U) (hu : U ≤ m) {k : ℕ} (hk : 0 < k) :
    ∀ᵐ y ∂μ, (I y).map (a (posNat k) y).toEmbedding = I (T.T (posNat k) y) := by
  filter_upwards [h.subset hk,Action.static_size (h.size_measurable hu) (h.monotone k hk)]
    with y hy hy'
  apply Finset.eq_of_subset_of_card_le hy
  rw [Finset.card_map]
  exact le_of_eq hy'

theorem Family.move (h : Family T a I U) (hu : U ≤ m) (q : D) :
    ∀ᵐ y ∂μ, ∀ e ∈ I y, a q y e ∈ I (T.T q y) := by
  obtain ⟨d,n,hd,hn,eq⟩ := denominator q
  filter_upwards [h.transport.compose (posNat d) q, h.integral n hn,
    (T.preserves q).quasiMeasurePreserving.ae (h.integer hu hd)] with y hq hy hd' e he
  have he' := hy e he
  rw [← eq,hq,T.mul,← hd'] at he'
  obtain ⟨z,hz,hz'⟩ := Finset.mem_map.mp he'
  have hz'' : z = a q y e := (a (posNat d) (T.T q y)).injective hz'
  exact hz'' ▸ hz

end Pythagorean.Labels
