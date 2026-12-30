import Pythagorean.TestCriterion

/-!
# Pulling a scalar mixing test back to a joining
-/

noncomputable section

namespace Pythagorean.Relative

open MeasureTheory Set Filter

variable {Ω Z X : Type} [MeasurableSpace Ω] [MeasurableSpace Z] [MeasurableSpace X]
  {ρ : Measure Ω} {κ : Measure Z} [IsProbabilityMeasure ρ] [IsProbabilityMeasure κ]
  {T : Action ρ} {R : Action κ} {θ : Ω → Z} {π : Ω → X} {w : ℕ → Weights} {g : Z → ℝ}

omit [IsProbabilityMeasure ρ] [IsProbabilityMeasure κ] in
theorem integral_factor (ht : MeasurePreserving θ ρ κ) (hg : Integrable g κ) :
    (∫ x, g (θ x) ∂ρ) = ∫ z, g z ∂κ := by
  have hh : AEStronglyMeasurable g (ρ.map θ) := by rw [ht.map_eq]; exact hg.aestronglyMeasurable
  exact (integral_map ht.measurable.aemeasurable hh).symm.trans (by rw [ht.map_eq])

omit [IsProbabilityMeasure κ] in
theorem MixingTest.product (hg : MixingTest R w g) (p q : Param) :
    Integrable (fun z => translates R g p z * translates R g q z) κ := by
  have h₁ (i) := (R.preserves (legRatio i)).integrable_comp_of_integrable hg.1
  obtain ⟨L,_,hL⟩ := hg.2.1
  refine (h₁ p).mul_bdd (c := L) (h₁ q).aestronglyMeasurable ?_
  simp only [Real.norm_eq_abs]
  exact (R.preserves _).quasiMeasurePreserving.ae hL

omit [IsProbabilityMeasure ρ] [IsProbabilityMeasure κ] in
theorem MixingTest.pull (hg : MixingTest R w g) (ht : MeasurePreserving θ ρ κ)
    (he : ∀ q x, θ (T.T q x) = R.T q (θ x)) : MixingTest T w (g ∘ θ) := by
  refine ⟨ht.integrable_comp_of_integrable hg.1,?_,?_⟩
  · obtain ⟨L,hl,hL⟩ := hg.2.1
    exact ⟨L,hl,ht.quasiMeasurePreserving.ae hL⟩
  · have hcorr (p q) :
        correlation ρ (translates T (g ∘ θ)) p q = correlation κ (translates R g) p q := by
      simp only [correlation,translates,Function.comp_apply,he]
      exact integral_factor ht (hg.product p q)
    simpa only [energy,hcorr] using hg.2.2

def tests (ρ : Measure Ω) (κ : Measure Z) (θ : Ω → Z) : Set (Ω → ℝ) :=
  {h | ∃ f : Z → ℝ, Integrable f κ ∧ h = center ρ (f ∘ θ)}

omit [IsProbabilityMeasure κ] in
theorem tests_centered (ht : MeasurePreserving θ ρ κ) :
    ∀ h ∈ tests ρ κ θ, Integrable h ρ ∧ (∫ x, h x ∂ρ) = 0 := by
  rintro _ ⟨f,hf,rfl⟩
  have hi := ht.integrable_comp_of_integrable hf
  exact ⟨hi.sub (integrable_const _),by
    unfold center
    rw [integral_sub hi (integrable_const _), integral_const,probReal_univ,one_smul,sub_self]⟩

omit [IsProbabilityMeasure ρ] [IsProbabilityMeasure κ] in
theorem MixingTest.products_in (hg : MixingTest R w g)
    (he : ∀ q x, θ (T.T q x) = R.T q (θ x)) :
    ProductsIn ρ (tests ρ κ θ) (translates T (g ∘ θ)) := by
  intro p q
  refine ⟨fun z => translates R g p z * translates R g q z, hg.product p q,?_⟩
  simp only [translates,Function.comp_def,he]

end Pythagorean.Relative
