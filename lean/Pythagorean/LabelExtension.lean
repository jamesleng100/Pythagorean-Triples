import Pythagorean.Representation
import Pythagorean.Independence

/-!
# From an ergodic extension with a countable representation to partition regularity

The weight, extension and finite-orbit problems are separate hypotheses.
-/

noncomputable section

namespace Pythagorean

open MeasureTheory Filter TopologicalSpace Relative Labels

variable {ι X : Type}

structure LabelExtension (B : MeasurableSpace X) [m : MeasurableSpace X]
    {μ : Measure X} (S : Action μ) (u : ι → Weights) (P : Ultrafilter ι) where
  Y : Type
  U : MeasurableSpace Y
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
  ambient : U ≤ n
  projects : MeasurePreserving σ ρ μ
  equivariant : ∀ q, ∀ᵐ y ∂ρ, σ (T.T q y) = S.T q (σ y)
  base : Measurable[U,B] σ
  law : Relative.PreservesLaw ρ μ σ U B
  invariant : T.Invariant U
  mixes : OrdinaryMixing T U
  ergodic : Invariant.JointlyErgodic T.T ρ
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
  d : ℕ → Labels.Mode U T G
  represents : Labels.Represents u P d

attribute [instance] LabelExtension.n LabelExtension.top LabelExtension.compact
  LabelExtension.metr LabelExtension.borel LabelExtension.standard LabelExtension.prob
  LabelExtension.metricK LabelExtension.compactK LabelExtension.measK LabelExtension.borelK
  LabelExtension.comm LabelExtension.metricG LabelExtension.topGroup LabelExtension.compactG
  LabelExtension.measG LabelExtension.borelG

variable {B : MeasurableSpace X} [m : MeasurableSpace X]
  {μ : Measure X} {S : Action μ} {u : ι → Weights} {P : Ultrafilter ι}

theorem LabelExtension.square (e : LabelExtension B S u P)
    (hu : RespectsTriangles u P) (hk : KernelProblem u P) : Nonempty (SquareExtension B S u P) := by
  have hd := e.represents.detects hu hk e.ambient e.invariant e.ergodic
  obtain ⟨Φ,hv,hs⟩ := hd.cancels
  exact SquareExtension.of_visible e.ambient e.projects e.equivariant e.base e.law e.invariant
    e.mixes e.code e.full hv hs

def RepresentationProblem (w : ℕ → Weights) (u : ι → Weights) (P : Ultrafilter ι) : Prop :=
  ∀ {X : Type} [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (S : Action μ), (∀ a, Continuous (S.T a)) → Invariant.JointlyErgodic S.T μ →
    OppositeProperty S w u P ∧ Nonempty (LabelExtension (least S w) S u P)

theorem RepresentationProblem.least_square {w : ℕ → Weights} (h : RepresentationProblem w u P)
    (hu : RespectsTriangles u P) (hk : KernelProblem u P) :
    LeastSquareProperty w u P := by
  intro X _ _ _ _ _ μ _ S hc he
  obtain ⟨ho,⟨e⟩⟩ := h μ S hc he
  exact ⟨ho, e.square hu hk⟩

theorem partitionRegular_of_representation {w : ℕ → Weights}
    (hu : RespectsTriangles u P) (hp : PairProperty u P) (hk : KernelProblem u P)
    (h : RepresentationProblem w u P) : PartitionRegular :=
  partitionRegular_of_least hu hp (h.least_square hu hk)

end Pythagorean
