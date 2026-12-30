import Pythagorean.SquareCriterion

/-!
# A colour-independent analytic target

The square-list inverse theorem is still a hypothesis. All inputs here
are defined using actions, factors and explicitly weighted estimates.
No joining, reference point or colouring occurs in these inputs.
-/

noncomputable section

namespace Pythagorean

open MeasureTheory Filter Transport TopologicalSpace
open Pythagorean.Ordering

variable {ι X : Type}

/-- The extension in the weighted characteristic factor argument.
    Only the two ordinary mixing estimates needed for stability are
    requested. There is no ergodicity condition on the extension itself. -/
structure SquareExtension (B : MeasurableSpace X) [m : MeasurableSpace X]
    {μ : Measure X} (S : Action μ) (u : ι → Weights) (P : Ultrafilter ι) where
  Y : Type
  U : MeasurableSpace Y
  Z : MeasurableSpace Y
  [n : MeasurableSpace Y]
  [top : TopologicalSpace Y]
  [compact : CompactSpace Y]
  [metr : MetrizableSpace Y]
  [borel : BorelSpace Y]
  [standard : StandardBorelSpace Y]
  ρ : Measure Y
  [prob : IsProbabilityMeasure ρ]
  T : Action ρ
  σ : Y → X
  le : U ≤ Z
  ambient : Z ≤ n
  projects : MeasurePreserving σ ρ μ
  equivariant : ∀ q, ∀ᵐ y ∂ρ, σ (T.T q y) = S.T q (σ y)
  base : Measurable[U,B] σ
  law : Relative.PreservesLaw ρ μ σ U B
  invariant : T.Invariant U
  mixes : OrdinaryMixing T U
  cancels : SlotCancellation T u P Z
  K : Type
  [metricK : MetricSpace K]
  [compactK : CompactSpace K]
  [measK : MeasurableSpace K]
  [borelK : BorelSpace K]
  k : Y → K
  code : Measurable[U,measK] k
  full : U ≤ measK.comap k
  G : Type
  [comm : CommGroup G]
  [metricG : MetricSpace G]
  [topGroup : IsTopologicalGroup G]
  [compactG : CompactSpace G]
  [measG : MeasurableSpace G]
  [borelG : BorelSpace G]
  s : ℕ → ℕ
  φ : ∀ i, Y → Tuple (s i) G
  τ : D → Y → Orders s
  c : ∀ i, ℕ → Y → Tuple (s i) G
  measurable : ∀ i, Measurable (φ i)
  square : ∀ i, SquareList T (φ i) (fun a y => τ (posNat a) y i) (c i) U
  index : ∀ q, Measurable (τ q)
  identity : ∀ᵐ y ∂ρ, τ 1 y = 1
  compose : ∀ a d, ∀ᵐ y ∂ρ, τ (a*d) y = τ a (T.T d y) * τ d y
  generates : Z ≤ U ⊔ (inferInstance : MeasurableSpace (Tuples s G)).comap
    (fun y i => φ i y)

attribute [instance] SquareExtension.n SquareExtension.top SquareExtension.compact
  SquareExtension.metr SquareExtension.borel SquareExtension.standard SquareExtension.prob
  SquareExtension.metricK SquareExtension.compactK SquareExtension.measK SquareExtension.borelK
  SquareExtension.comm SquareExtension.metricG SquareExtension.topGroup SquareExtension.compactG
  SquareExtension.measG SquareExtension.borelG

variable {B : MeasurableSpace X} [m : MeasurableSpace X]
  {μ : Measure X} [IsProbabilityMeasure μ] {S : Action μ}
  {u : ι → Weights} {P : Ultrafilter ι}

theorem SquareExtension.models (e : SquareExtension B S u P)
    (hu : RespectsTriangles u P) (hp : PairProperty u P)
    (hB : B ≤ m) (hb : FirstProperty S u P B) {r : ℕ} {C : X → Fin r} (hc : Measurable C) :
    HasModels S C :=
  HasModels.of_squares u P hu hp hb hc hB e.le e.ambient e.projects e.equivariant
    e.base e.law e.invariant e.mixes e.cancels e.code e.full e.measurable e.square
    e.index e.identity e.compose e.generates

/-- A base with first-coordinate independence and a square-list characteristic factor
    upstairs. The choice of both may depend on the system. -/
def SquareFactorProperty (u : ι → Weights) (P : Ultrafilter ι) : Prop :=
  ∀ {X : Type} [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X]
    [n : MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (S : Action μ), (∀ a, Continuous (S.T a)) → Invariant.JointlyErgodic S.T μ →
    ∃ B : MeasurableSpace X, B ≤ n ∧ FirstProperty (m := n) S u P B ∧ Nonempty (SquareExtension B (m := n) S u P)

theorem SquareFactorProperty.models (h : SquareFactorProperty u P)
    (hu : RespectsTriangles u P) (hp : PairProperty u P) : WeightedModelTheorem := by
  intro X _ _ _ n _ μ _ S hs he r C hc
  obtain ⟨B,hB,hb,⟨e⟩⟩ := h μ S hs he
  let _ : MeasurableSpace X := n
  exact e.models hu hp hB hb hc.measurable

theorem partitionRegular_of_squares (hu : RespectsTriangles u P)
    (hp : PairProperty u P) (h : SquareFactorProperty u P) : PartitionRegular :=
  partitionRegular_of_models (h.models hu hp)

end Pythagorean
