import Pythagorean.CopyAction

/-!
# The two samples agree over the common factor
-/

noncomputable section

namespace Pythagorean.Copy

open MeasureTheory Set Filter TopologicalSpace

variable {R Y G : Type*} {U : MeasurableSpace Y} [m : MeasurableSpace R]
  [n : MeasurableSpace Y] [StandardBorelSpace Y]
  {η : Measure R} {μ : Measure Y} [IsProbabilityMeasure η] [IsProbabilityMeasure μ]
  {π : R → Y}

theorem Base.no_crossing (h : Base η μ π U) {B : Set Y} (hb : MeasurableSet[U] B) :
    h.law ((π ⁻¹' Bᶜ) ×ˢ B) = 0 := by
  have hm := h.le _ hb
  have hf : Integrable (B.indicator (fun _ => (1:ℝ))) μ :=
    (integrable_const _).indicator hm
  have he := h.rectangle (h.proj.measurable hm.compl) hm
  rw [condExp_of_stronglyMeasurable h.le (stronglyMeasurable_const.indicator hb) hf] at he
  have hz : h.law.real ((π ⁻¹' Bᶜ) ×ˢ B) = 0 := by
    rw [he]
    exact setIntegral_eq_zero_of_forall_eq_zero fun w hw =>
      indicator_of_notMem (show π w ∉ B from hw) _
  exact ((ENNReal.toReal_eq_zero_iff _).mp hz).resolve_right (measure_ne_top _ _)

theorem Base.same_set (h : Base η μ π U) {B : Set Y} (hb : MeasurableSet[U] B) :
    ∀ᵐ t ∂h.law, t.2 ∈ B → π t.1 ∈ B := by
  rw [ae_iff]
  refine measure_mono_null ?_ (h.no_crossing hb)
  intro t ht
  change ¬ (t.2 ∈ B → π t.1 ∈ B) at ht
  rw [Classical.not_imp] at ht
  exact ⟨ht.2,ht.1⟩

theorem Base.same_code [TopologicalSpace G] [SecondCountableTopology G] [T1Space G]
    [g : MeasurableSpace G] [BorelSpace G] (h : Base η μ π U)
    {c : Y → G} (hc : Measurable[U,g] c) :
    ∀ᵐ t ∂h.law, c t.2 = c (π t.1) := by
  let _ : Countable (countableBasis G) := (countable_countableBasis G).to_subtype
  have he : ∀ᵐ t ∂h.law, ∀ B : countableBasis G, c t.2 ∈ B.val → c (π t.1) ∈ B.val :=
    ae_all_iff.mpr fun B =>
      h.same_set (hc ((isBasis_countableBasis G).isOpen B.property).measurableSet)
  filter_upwards [he] with t ht
  by_contra hne
  have hx : c t.2 ∈ ({c (π t.1)} : Set G)ᶜ := hne
  obtain ⟨B,hB,hxB,hs⟩ := (isBasis_countableBasis G).exists_subset_of_mem_open hx
    isClosed_singleton.isOpen_compl
  exact hs (ht ⟨B,hB⟩ hxB) rfl

end Pythagorean.Copy

