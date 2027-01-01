import Pythagorean.FrameSelect

/-!
# Fix one source landing at a positive set of targets
-/

noncomputable section

namespace Pythagorean.Components

open Filter MeasureTheory ProbabilityTheory Set Function
open scoped ProbabilityTheory

variable {X Y Ω : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Ω]
  [StandardBorelSpace X] [StandardBorelSpace Y] [StandardBorelSpace Ω]
  {μ : Measure X} [IsProbabilityMeasure μ] {ν : Measure Y} [IsProbabilityMeasure ν]
  {σ : Measure Ω} [IsProbabilityMeasure σ]

theorem positive_section {S : Set (X × Y)} (hS : MeasurableSet S)
    (hs : (μ.prod ν) S ≠ 0) : ∃ x, ν {y | (x,y) ∈ S} ≠ 0 := by
  by_contra! he
  apply hs
  rw [Measure.prod_apply hS]
  have ht (x : X) : ν (Prod.mk x ⁻¹' S) = 0 := he x
  simp_rw [ht,lintegral_zero]

theorem common_source {l r : Ω → X} (hl : Measurable l) (hr : Measurable r)
    (ha : σ.map (fun w => (l w,r w)) ≪ μ.prod μ)
    {π : X → Y} (hπ : Measurable π) {p : Ω → Prop} (h : ∀ᵐ w ∂σ, p w) :
    ∃ (x : X) (B : Set Y) (f : Y → Ω), MeasurableSet B ∧ μ (π ⁻¹' B) ≠ 0 ∧ Measurable f ∧
      ∀ y ∈ B, l (f y) = x ∧ π (r (f y)) = y ∧ p (f y) := by
  let F (w : Ω) := (l w,π (r w))
  have hF : Measurable F := hl.prodMk (hπ.comp hr)
  let ρ := σ.map F
  have hp : MeasurePreserving F σ ρ := ⟨hF,rfl⟩
  haveI : IsProbabilityMeasure ρ := Measure.isProbabilityMeasure_map hF.aemeasurable
  obtain ⟨s,hs,he⟩ := right_inverse_ae hp h
  obtain ⟨S,hS,h₁,h₂⟩ := typical_set he
  have h₃ : ρ S ≠ 0 := by
    intro hz
    obtain ⟨z,hz',hz''⟩ := (h₁.and (measure_eq_zero_iff_ae_notMem.mp hz)).exists
    exact hz'' hz'
  let κ := μ.map π
  haveI : IsProbabilityMeasure κ := Measure.isProbabilityMeasure_map hπ.aemeasurable
  have h₄ : (μ.prod κ) S ≠ 0 := by
    intro hz
    have H : MeasurePreserving (Prod.map id π) (μ.prod μ) (μ.prod κ) :=
      (MeasurePreserving.id μ).prod (show MeasurePreserving π μ κ from ⟨hπ,rfl⟩)
    apply h₃
    have hh := ha ((H.measure_preimage hS.nullMeasurableSet).trans hz)
    rw [Measure.map_apply (hl.prodMk hr) (H.measurable hS)] at hh
    rw [show ρ = σ.map F from rfl,Measure.map_apply hF hS]
    exact hh
  obtain ⟨x,hx⟩ := positive_section hS h₄
  have hb : MeasurableSet {y | (x,y) ∈ S} := measurable_prodMk_left hS
  rw [show κ = μ.map π from rfl,Measure.map_apply hπ hb] at hx
  refine ⟨x,_,fun y => s (x,y),hb,hx,hs.comp measurable_prodMk_left,?_⟩
  intro y hy
  obtain ⟨hw,ht⟩ := h₂ (x,y) hy
  exact ⟨congrArg Prod.fst hw,congrArg Prod.snd hw,ht⟩

end Pythagorean.Components

