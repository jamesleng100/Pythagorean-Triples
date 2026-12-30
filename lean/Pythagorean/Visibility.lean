import Pythagorean.Visible

/-!
# A square extension from countably many transported entries
-/

noncomputable section

namespace Pythagorean

open MeasureTheory Filter TopologicalSpace

variable {X Y K G ι : Type} {B : MeasurableSpace X} [m : MeasurableSpace X]
  {μ : Measure X} {S : Action μ} {u : ι → Weights} {P : Ultrafilter ι}
  {U : MeasurableSpace Y} [n : MeasurableSpace Y] {ρ : Measure Y}
  [IsProbabilityMeasure ρ] {T : Action ρ} {σ : Y → X}
  [TopologicalSpace Y] [CompactSpace Y] [MetrizableSpace Y] [BorelSpace Y]
  [StandardBorelSpace Y]
  [MetricSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  [CommGroup G] [MetricSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]

theorem SquareExtension.of_visible (hu : U ≤ n)
    (hσ : MeasurePreserving σ ρ μ) (heσ : ∀ q, ∀ᵐ y ∂ρ, σ (T.T q y) = S.T q (σ y))
    (hσB : Measurable[U,B] σ) (hlaw : Relative.PreservesLaw ρ μ σ U B)
    (hi : T.Invariant U) (hm : OrdinaryMixing T U)
    {k : Y → K} (hk : Measurable[U, ‹MeasurableSpace K›] k)
    (hfull : U ≤ (inferInstance : MeasurableSpace K).comap k)
    {F : ℕ → Y → G} (hv : ∀ i, Visible T (F i) U)
    (hslot : SlotCancellation T u P (phaseFactor U F)) : Nonempty (SquareExtension B S u P) := by
  have hh (i) : ∃ (L : PhaseList U T G) (j : Fin L.size), ∀ y, L.φ y j = F i y := hv i
  choose L j hj using hh
  exact ⟨{
    Y := Y
    U := U
    Z := phaseFactor U F
    ρ := ρ
    T := T
    σ := σ
    le := le_sup_left
    ambient := phaseFactor_le hu (fun i => (hv i).measurable)
    projects := hσ
    equivariant := heσ
    base := hσB
    law := hlaw
    invariant := hi
    mixes := hm
    cancels := hslot
    K := K
    k := k
    code := hk
    full := hfull
    G := G
    s := PhaseList.sizes L
    φ := fun i => (L i).φ
    τ := PhaseList.cocycle L
    c := fun i => (L i).c
    measurable := fun i => (L i).measurable
    square := fun i => (L i).square
    index := PhaseList.measurable_cocycle L hu
    identity := PhaseList.one_cocycle L
    compose := PhaseList.mul_cocycle L
    generates := PhaseList.generates L j hj
  }⟩

end Pythagorean
