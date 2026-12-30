import Pythagorean.Reference
import Pythagorean.ErgodicCorrespondence

/-!
# Exact remaining structural input

The implications in this file take an explicit hypothesis. The construction
of suitable models for arbitrary actions is the unresolved analytical step.
No postulates are introduced.
-/

noncomputable section

namespace Pythagorean

open Reference Set MeasureTheory Filter
open scoped ENNReal

variable {X : Type} [MeasurableSpace X] {μ : Measure X} {r : ℕ}

/-- A finite approximation to the weighted factor on the extension with a
    reference point. The approximation tolerance is global in L¹. -/
structure Model (S : Action μ) (C : X → Fin r) (d : Fin r → X → ℝ) (η : ℝ) where
  V : Type
  W : MeasurableSpace V
  Z : MeasurableSpace V
  [m : MeasurableSpace V]
  hW : W ≤ Z
  hZ : Z ≤ m
  ν : Measure V
  [prob : IsProbabilityMeasure ν]
  T : Action ν
  π : V → X
  projection : MeasurePreserving π ν μ
  equivariant : ∀ q, ∀ᵐ v ∂ν, π (T.T q v) = S.T q (π v)
  means : Means ν W (C ∘ π) (fun i => d i ∘ π)
  J : Joining ν
  supported : J.Supported T
  pair : J.PairBound
  independent : ∀ I δ, J.FirstIndependent (palette (fun i => d i ∘ π) I δ)
  stable : J.Stable W
  projected : Projected J (C ∘ π) Z
  K : Type
  [metricK : MetricSpace K]
  [compactK : CompactSpace K]
  [measK : MeasurableSpace K]
  [borelK : BorelSpace K]
  G : Type
  [comm : CommGroup G]
  [metricG : MetricSpace G]
  [topGroup : IsTopologicalGroup G]
  [compactG : CompactSpace G]
  [measG : MeasurableSpace G]
  [borelG : BorelSpace G]
  k : V → K
  hk : Measurable[W, measK] k
  z : V → G
  hz : Measurable z
  power : ∀ n : ℕ, 0 < n → ∀ᵐ v ∂ν, z (T.T (posNat n) v) = z v ^ (n^2)
  Q : K × G → Fin r → ℝ
  continuous : Continuous Q
  integrable : ∀ i, Integrable
    (fun v => |(ν[flag (C ∘ π) i | Z]) v - Q (k v,z v) i|) ν
  error : (∫ v, discrepancy (fun i => ν[flag (C ∘ π) i | Z])
    (fun i v => Q (k v,z v) i) v ∂ν) < η

attribute [instance] Model.m Model.prob Model.metricK Model.compactK Model.measK Model.borelK
  Model.comm Model.metricG Model.topGroup Model.compactG Model.measG Model.borelG

/-- The same conditional means work at every tolerance, even when other
    parts of the model are enlarged. -/
def HasModels (S : Action μ) (C : X → Fin r) : Prop :=
  ∃ d : Fin r → X → ℝ, (∀ i, Measurable (d i)) ∧ (∀ᵐ x ∂μ, ∀ i, 0 ≤ d i x) ∧
    ∀ η : ℝ, 0 < η → Nonempty (Model S C d η)


theorem HasModels.recurrence [IsProbabilityMeasure μ] {S : Action μ} {C : X → Fin r}
    (h : HasModels S C) (hc : Measurable C) : ∃ p : Param, 0 < μ (S.hit C p) := by
  obtain ⟨d, hd, hn, models⟩ := h
  obtain ⟨I,δ,hδ,hD⟩ := positive_palette d hn
  let ε := δ^2 / 4
  have he : 0 < ε := by unfold ε; positivity
  have hgap : 3 * ε < δ^2 := by unfold ε; nlinarith [sq_pos_of_pos hδ]
  have hmass : 0 < μ.real (palette d I δ) := ENNReal.toReal_pos hD.ne' (measure_ne_top _ _)
  obtain ⟨M⟩ := models _ (mul_pos he hmass)
  have heq : M.ν.real (palette (fun i => d i ∘ M.π) I δ) = μ.real (palette d I δ) :=
    congrArg ENNReal.toReal
      (M.projection.measure_preimage (measurable_palette hd I δ).nullMeasurableSet)
  have hsmall := M.error.trans_eq (congrArg (ε * ·) heq.symm)
  have hC := hc.comp M.projection.measurable
  have hp := M.supported.phase M.hz M.power
  obtain ⟨a,ha⟩ := positive_diagonal M.hW M.hZ M.stable hC M.means M.projected M.pair
    hδ he hgap (M.independent I δ) M.hk M.hz hp M.continuous M.integrable hsmall
  obtain ⟨p,hp⟩ := M.supported.hit hC ha
  exact ⟨p, hit_downstairs M.projection M.equivariant hc hp⟩

/-- This statement contains the outstanding work. It makes no reference
    to the existence of a monochromatic parameter pair. -/
def WeightedModelTheorem : Prop :=
  ∀ {X : Type} [TopologicalSpace X] [CompactSpace X] [TopologicalSpace.MetrizableSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (S : Action μ), (∀ a, Continuous (S.T a)) → Invariant.JointlyErgodic S.T μ →
    ∀ (r : ℕ) (C : X → Fin r), Continuous C → HasModels S C

theorem partitionRegular_of_models (h : WeightedModelTheorem) : PartitionRegular := by
  apply partitionRegular_iff_ergodic.mpr
  intro r X _ _ _ _ _ μ _ S hs he C hc
  exact (h μ S hs he r C hc).recurrence hc.measurable

end Pythagorean

