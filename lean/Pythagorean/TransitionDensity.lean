import Pythagorean.TransitionTest

/-!
# Densities of dominated couplings on a sigma-finite space
-/

noncomputable section

namespace Pythagorean.Cross

open MeasureTheory Filter Set
open scoped ENNReal InnerProductSpace InnerProduct ComplexConjugate

variable {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X]
  {σ : Measure Ω} {μ : Measure X} [SigmaFinite μ] {a b : Ω → X} {C : ℝ≥0∞}


structure Density (σ : Measure Ω) (μ : Measure X) (a b : Ω → X) (C : ℝ≥0∞) : Prop where
  left : MeasurePreserving a σ μ
  right : MeasurePreserving b σ μ
  finite : C ≠ ∞
  dom : σ.map (fun w => (a w,b w)) ≤ C • μ.prod μ

namespace Density

abbrev joint (σ : Measure Ω) (a b : Ω → X) := σ.map (fun w => (a w,b w))

def derivative (σ : Measure Ω) (μ : Measure X) (a b : Ω → X) :=
  (joint σ a b).rnDeriv (μ.prod μ)

theorem der_meas : Measurable (derivative σ μ a b) := Measure.measurable_rnDeriv _ _

variable (d : Density σ μ a b C)

include d

theorem pair : MeasurePreserving (fun w => (a w,b w)) σ (joint σ a b) :=
  ⟨d.left.measurable.prodMk d.right.measurable,rfl⟩

theorem first : MeasurePreserving Prod.fst (joint σ a b) μ := by
  refine ⟨measurable_fst,?_⟩
  rw [joint,Measure.map_map measurable_fst d.pair.measurable]
  exact d.left.map_eq

theorem sigma : SigmaFinite (joint σ a b) := by
  apply SigmaFinite.of_map _ d.first.measurable.aemeasurable
  rw [d.first.map_eq]
  infer_instance

theorem ac : joint σ a b ≪ μ.prod μ := by
  intro s hs
  apply le_bot_iff.mp
  have ht := d.dom s
  rw [Measure.smul_apply,hs,smul_zero] at ht
  exact ht

theorem bound : ∀ᵐ z ∂μ.prod μ, derivative σ μ a b z ≤ C := by
  change derivative σ μ a b ≤ᵐ[μ.prod μ] fun _ => C
  refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite der_meas ?_
  intro s _ _
  rw [setLIntegral_const]
  exact (Measure.setLIntegral_rnDeriv_le s).trans (d.dom s)

theorem mass : ∀ᵐ x ∂μ, (∫⁻ y, derivative σ μ a b (x,y) ∂μ) = 1 := by
  haveI := d.sigma
  have hm : Measurable (derivative σ μ a b) := der_meas
  refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite hm.lintegral_prod_right' measurable_const ?_
  intro s hs _
  have he : Prod.fst ⁻¹' s = (s ×ˢ (univ : Set X)) := by ext; simp
  rw [← lintegral_prod _ hm.aemeasurable,Measure.restrict_prod_eq_prod_univ,← he,
    ← withDensity_apply _ (measurable_fst hs),derivative,Measure.withDensity_rnDeriv_eq _ _ d.ac,
    d.first.measure_preimage hs.nullMeasurableSet,setLIntegral_const,one_mul]

end Density
end Pythagorean.Cross

