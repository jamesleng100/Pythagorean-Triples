import Mathlib

/-!
# A reverse Fatou property stable under successive limits

For bounded measurable arrays one can choose a measurable upper
envelope which respects eventual pointwise bounds. The integral of
this envelope is an upper bound in the limit. We check the property
before passing to any finer ultrafilter.
-/

noncomputable section

namespace Pythagorean.Successive

open Filter MeasureTheory Set
open scoped Topology

variable {I J X : Type} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
  {F : Filter I} {G : Filter J} {f : I → X → ℝ} {B : ℝ}

/-- A bounded version of reverse Fatou, retaining measurability. -/
def Fatou (F : Filter I) : Prop :=
  ∀ {X : Type} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (f : I → X → ℝ) (B : ℝ), (∀ i, Measurable (f i)) → (∀ i x, |f i x| ≤ B) →
    ∃ g : X → ℝ, Measurable g ∧ (∀ x, |g x| ≤ B) ∧
      (∀ x a, (∀ᶠ i in F, f i x ≤ a) → g x ≤ a) ∧
      (∀ x a, (∀ᶠ i in F, a ≤ f i x) → a ≤ g x) ∧
      ∀ b, (∫ x, g x ∂μ) < b → ∀ᶠ i in F, (∫ x, f i x ∂μ) < b

theorem Fatou.curry (hF : Fatou F) (hG : Fatou G) : Fatou (F.curry G) := by
  intro Y _ ν _ a c hm hb
  choose g hgm hgb hgu hgl hgt using
    (fun i => hG ν (fun j => a (i,j)) c (fun j => hm _) (fun j => hb _))
  obtain ⟨v,hv,hvb,hvu,hvl,hvt⟩ := hF ν g c hgm hgb
  refine ⟨v,hv,hvb,?_,?_,?_⟩
  · intro x d h
    exact hvu x d ((eventually_curry_iff.mp h).mono fun i hi => hgu i x d hi)
  · intro x d h
    exact hvl x d ((eventually_curry_iff.mp h).mono fun i hi => hgl i x d hi)
  · intro b hh
    exact eventually_curry_iff.mpr ((hvt b hh).mono fun i hi => hgt i b hi)

omit [MeasurableSpace X] in
theorem envelope_unique {a g : X → ℝ}
    (hu : ∀ x b, (∀ᶠ i in F, f i x ≤ b) → g x ≤ b)
    (hl : ∀ x b, (∀ᶠ i in F, b ≤ f i x) → b ≤ g x)
    (ht : ∀ x, Tendsto (fun i => f i x) F (𝓝 (a x))) : g = a := by
  funext x
  apply le_antisymm
  · by_contra! hx
    obtain ⟨b,hb,hb'⟩ := exists_between hx
    exact (not_le.mpr hb') (hu x b ((ht x).eventually (ge_mem_nhds hb)))
  · by_contra! hx
    obtain ⟨b,hb,hb'⟩ := exists_between hx
    exact (not_le.mpr hb) (hl x b ((ht x).eventually (le_mem_nhds hb')))

theorem Fatou.measurable (h : Fatou F) (μ : Measure X) [IsFiniteMeasure μ] {a : X → ℝ}
    (hm : ∀ i, Measurable (f i)) (hb : ∀ i x, |f i x| ≤ B)
    (ht : ∀ x, Tendsto (fun i => f i x) F (𝓝 (a x))) : Measurable a := by
  obtain ⟨g,hg,_,hu,hl,_⟩ := h μ f B hm hb
  rwa [envelope_unique hu hl ht] at hg

theorem Fatou.dominated (h : Fatou F) (hm : ∀ i, Measurable (f i))
    (hb : ∀ i x, |f i x| ≤ B) (hn : ∀ i x, 0 ≤ f i x)
    (ht : ∀ x, Tendsto (fun i => f i x) F (𝓝 0)) :
    Tendsto (fun i => ∫ x, f i x ∂μ) F (𝓝 0) := by
  obtain ⟨g,_,_,hu,hl,hi⟩ := h μ f B hm hb
  rw [envelope_unique (a := fun _ => 0) hu hl ht,integral_zero] at hi
  exact tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun i =>
    ha.trans_le (integral_nonneg (hn i)),hi⟩

end Pythagorean.Successive
