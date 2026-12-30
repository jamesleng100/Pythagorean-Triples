import Pythagorean.Defect
import Pythagorean.GraphSignal
import Pythagorean.KernelProblem

/-!
# A countable representation by triples of lines

The label groups and pullback cocycles can vary from one mode to the next.
No finiteness of the normalized orbit is built into a mode.
-/

noncomputable section

namespace Pythagorean.Labels

open MeasureTheory Filter

variable {Y ι : Type}

structure Mode (U : MeasurableSpace Y) [m : MeasurableSpace Y]
    {μ : Measure Y} (T : Action μ) (G : Type) [CommGroup G] [MeasurableSpace G] where
  A : Type
  [add : AddCommGroup A]
  [count : Countable A]
  [meas : MeasurableSpace A]
  [single : MeasurableSingletonClass A]
  H : Type
  [group : Group H]
  Λ : Type
  [comm : CommGroup Λ]
  [cq : Countable Λ]
  σ : H →* Λ
  γ : D → Λ
  R : H →* AddAut A
  L : Finset H
  h : D → Y → H
  F : A → Y → G
  x : A
  z : A
  t : A
  line : LineLaw T R h F U
  onto : Function.Surjective σ
  small : SmallKernel σ R
  near : ∀ q, ∀ᵐ y ∂μ, Near σ γ L q (h q y)
  one : ∀ᵐ y ∂μ, h 1 y = 1
  mul : ∀ q r, ∀ᵐ y ∂μ, h (q*r) y = h r y * h q (T.T r y)
  first : Sparse μ R h legOne
  second : Sparse μ R h legTwo
  ratio : Sparse μ R h legRatio

attribute [instance] Mode.add Mode.count Mode.meas Mode.single Mode.group Mode.comm Mode.cq

variable {U : MeasurableSpace Y} [m : MeasurableSpace Y] {μ : Measure Y}
  [IsProbabilityMeasure μ] {T : Action μ} {u : ι → Weights} {P : Ultrafilter ι}
  {G : Type} [CommGroup G] [MeasurableSpace G]

theorem Mode.escape (d : Mode U T G) (hu : RespectsTriangles u P) :
    Escape d.σ d.γ d.R u P :=
  ⟨d.onto,defect_of_near (T := T) d.near d.mul,
    d.first.escapes hu d.near d.small, d.second.escapes hu d.near d.small,
    d.ratio.escapes hu d.near d.small⟩

/-- A surviving test must have a nonzero coefficient on the middle
    line of a mode with a nonvanishing graph average. -/
def Represents (u : ι → Weights) (P : Ultrafilter ι) (d : ℕ → Mode U T G) : Prop :=
  ∀ f : Y → ℝ, Integrable f μ → Centered μ U f → (∀ᵐ y ∂μ, |f y| ≤ 1) →
    Survives T u P f → ∃ i, GraphSignal T u P (d i).F (d i).x (d i).z (d i).t U ∧
      ¬ Centered μ (onePhase U ((d i).F (d i).z)) f

variable [MeasurableMul₂ G] [MeasurableInv G]

theorem Mode.visible (d : Mode U T G) (hu : RespectsTriangles u P) (hk : KernelProblem u P)
    (hU : U ≤ m) (hi : T.Invariant U) (he : Invariant.JointlyErgodic T.T μ)
    (hs : GraphSignal T u P d.F d.x d.z d.t U) : Visible T (d.F d.z) U :=
  hs.visible (hk d.σ d.γ d.R d.small (d.escape hu)) d.near hU hi he d.one d.mul d.line

theorem Represents.detects {d : ℕ → Mode U T G} (h : Represents u P d)
    (hu : RespectsTriangles u P) (hk : KernelProblem u P)
    (hU : U ≤ m) (hi : T.Invariant U) (he : Invariant.JointlyErgodic T.T μ) :
    Detects T u P (fun i => (d i).F (d i).z) U := by
  intro f hf hc hb hs
  obtain ⟨i,hi',hn⟩ := h f hf hc hb hs
  exact ⟨i,(d i).visible hu hk hU hi he hi',hn⟩

end Pythagorean.Labels
