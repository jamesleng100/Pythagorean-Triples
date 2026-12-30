import Pythagorean.Joining

/-!
# Extending tests on rectangles to a whole coordinate
-/

noncomputable section

namespace Pythagorean

open Set MeasureTheory MeasurableSpace

variable {Ω R Y : Type*} [MeasurableSpace Ω] [MeasurableSpace R] [MeasurableSpace Y]
  {μ : Measure Ω} {f : Ω → ℝ} {a : Ω → R × Y}

/-- A signed test vanishes on the pullback of a product space if
    it vanishes on the pullbacks of all its measurable rectangles. -/
theorem zero_on_prod (ha : Measurable a) (hf : Integrable f μ)
    (h : ∀ A B, MeasurableSet A → MeasurableSet B → (∫ t in a ⁻¹' (A ×ˢ B), f t ∂μ) = 0)
    {E : Set (R × Y)} (he : MeasurableSet E) : (∫ t in a ⁻¹' E, f t ∂μ) = 0 := by
  have hu : (∫ t, f t ∂μ) = 0 := by
    simpa using h univ univ MeasurableSet.univ MeasurableSet.univ
  refine MeasurableSpace.induction_on_inter
    (C := fun E _ => (∫ t in a ⁻¹' E, f t ∂μ) = 0)
    generateFrom_prod.symm isPiSystem_prod (by simp) ?_ ?_ ?_ E he
  · rintro _ ⟨A,hA,B,hB,rfl⟩
    exact h A B hA hB
  · intro D hd ih
    rw [preimage_compl, setIntegral_compl (ha hd) hf, hu, ih, sub_self]
  · intro D hd hm ih
    have hp : Pairwise (Function.onFun Disjoint (fun i => a ⁻¹' D i)) :=
      fun _ _ hne => (hd hne).preimage _
    rw [preimage_iUnion, integral_iUnion (fun i => ha (hm i)) hp hf.integrableOn]
    simp only [ih, tsum_zero]

theorem zero_on_block {ν : Measure (R × Y)} (J : Joining ν) {B : Set (R × Y)}
    (hB : MeasurableSet B) {g : Three (R × Y) → ℝ} (hg : Integrable g J.law)
    (h : ∀ A C, MeasurableSet A → MeasurableSet C →
      (∫ t in block (A ×ˢ C) B, g t ∂J.law) = 0)
    {E : Set (R × Y)} (he : MeasurableSet E) : (∫ t in block E B, g t ∂J.law) = 0 := by
  have eq (D : Set (R × Y)) :
      left ⁻¹' D ∩ block univ B = block D B := by rw [inter_comm, ← block_inter, univ_inter]
  have ht (A C) (ha : MeasurableSet A) (hc : MeasurableSet C) :
      (∫ t in left ⁻¹' (A ×ˢ C), g t ∂J.law.restrict (block univ B)) = 0 := by
    rw [Measure.restrict_restrict' (measurable_block MeasurableSet.univ hB), eq]
    exact h _ _ ha hc
  have hz := zero_on_prod J.fst.measurable hg.integrableOn ht he
  rwa [Measure.restrict_restrict' (measurable_block MeasurableSet.univ hB), eq] at hz

end Pythagorean
