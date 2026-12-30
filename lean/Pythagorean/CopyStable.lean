import Pythagorean.RestrictedCopy
import Pythagorean.RectangleTest
import Pythagorean.CopyMixing

/-!
# Stability of the two slots on the relative copy

Only the original extension is required to mix. No assumption on
ergodicity of a product with the ordering group is used in this step.
-/

noncomputable section

namespace Pythagorean.Copy

open MeasureTheory Set Filter

variable {R Y ι : Type*} {U : MeasurableSpace Y} [m : MeasurableSpace R]
  [n : MeasurableSpace Y] [StandardBorelSpace Y]
  {η : Measure R} {μ : Measure Y} [IsProbabilityMeasure η] [IsProbabilityMeasure μ]
  {π : R → Y} {S : Action η} {T : Action μ} {u : ι → Weights} {F : Filter ι}

theorem Base.slot_zero (h : Base η μ π U) {J : Joining h.law}
    {B E : Set (R × Y)} (hb : MeasurableSet B) (he : MeasurableSet E)
    {a : Three (R × Y) → R × Y} (ha : MeasurePreserving a J.law h.law)
    (hz : ∀ A D C, MeasurableSet A → MeasurableSet D → MeasurableSet C →
      ∀ f : Y → ℝ, Integrable f μ → Centered μ U f →
      (∫ t in block (A ×ˢ D) B, tensor C f (a t) ∂J.law) = 0)
    {g : R × Y → ℝ} (hg : Integrable g h.law) (hc : Centered h.law (factor R U) g) :
    (∫ t in block E B, g (a t) ∂J.law) = 0 := by
  let L := J.law.restrict (block E B)
  let l := L.map a
  have hl : l ≤ h.law :=
    (Measure.map_mono Measure.restrict_le_self ha.measurable).trans_eq ha.map_eq
  have ht : ∀ C : Set R, MeasurableSet C → ∀ f : Y → ℝ, Integrable f μ → Centered μ U f →
      (∫ v in Prod.fst ⁻¹' C, f v.2 ∂l) = 0 := by
    intro C hC f hf hcf
    have hi := h.integrable_tensor hC hf
    rw [← integral_indicator (measurable_fst hC)]
    change (∫ v, tensor C f v ∂L.map a) = 0
    rw [integral_map ha.measurable.aemeasurable (hi.mono_measure hl).aestronglyMeasurable]
    exact zero_on_block J hb (ha.integrable_comp_of_integrable hi)
      (fun A D hA hD => hz A D C hA hD hC f hf hcf) he
  have hz' := h.test_all hl ht hg hc
  change (∫ v, g v ∂L.map a) = 0 at hz'
  rw [integral_map ha.measurable.aemeasurable (hg.mono_measure hl).aestronglyMeasurable] at hz'
  exact hz'

theorem Base.stable [F.NeBot] (h : Base η μ π U) (hi : T.Invariant U)
    (he : ∀ q, ∀ᵐ w ∂η, π (S.T q w) = T.T q (π w))
    (hm : RatioMixing T u F U) {J : Joining h.law}
    (hj : WeightedLimit (h.action hi he) u F J) : J.Stable (factor R U) := by
  intro E B hE hB f g hf hg hfg
  have hc : Centered h.law (factor R U) (f - g) := by
    intro D hd
    rw [integral_sub' hf.integrableOn hg.integrableOn,hfg D hd,sub_self]
  have hb := factor_le h.le _ hB
  have h₂ : (∫ t in block E B, (f-g) (mid t) ∂J.law) = 0 := by
    refine h.slot_zero (J := J) hb hE J.snd ?_ (hf.sub hg) hc
    intro A D C hA hD hC z hz hz'
    exact tendsto_nhds_unique
      (hj.mid (hA.prod hD) hb hb (h.integrable_tensor hC hz))
      (h.tensor_limit hi he hm hA hD hC hB hz hz' Param.second (Or.inl rfl))
  have h₃ : (∫ t in block E B, (f-g) (right t) ∂J.law) = 0 := by
    refine h.slot_zero (J := J) hb hE J.thd ?_ (hf.sub hg) hc
    intro A D C hA hD hC z hz hz'
    exact tendsto_nhds_unique
      (hj.last (hA.prod hD) hb hb (h.integrable_tensor hC hz))
      (h.tensor_limit hi he hm hA hD hC hB hz hz' Param.third (Or.inr rfl))
  simp only [Pi.sub_apply] at h₂ h₃
  have hmid (φ : R × Y → ℝ) (hφ : Integrable φ h.law) :
      Integrable (fun t => φ (mid t)) J.law := J.snd.integrable_comp_of_integrable hφ
  have hright (φ : R × Y → ℝ) (hφ : Integrable φ h.law) :
      Integrable (fun t => φ (right t)) J.law := J.thd.integrable_comp_of_integrable hφ
  rw [integral_sub (hmid f hf).integrableOn (hmid g hg).integrableOn] at h₂
  rw [integral_sub (hright f hf).integrableOn (hright g hg).integrableOn] at h₃
  exact ⟨sub_eq_zero.mp h₂, sub_eq_zero.mp h₃⟩

end Pythagorean.Copy
