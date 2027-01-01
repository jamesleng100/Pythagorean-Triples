import Pythagorean.TransitionDensity
import Pythagorean.CountingIntegral

/-!
# Representing the Markov operator by its Radon–Nikodym density
-/

noncomputable section

namespace Pythagorean.Cross

open MeasureTheory Filter Set
open scoped ENNReal InnerProductSpace InnerProduct ComplexConjugate

variable {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X]
  {σ : Measure Ω} {μ : Measure X} [SigmaFinite μ] {a b : Ω → X} {C : ℝ≥0∞}


namespace Density

variable (d : Density σ μ a b C)

include d

theorem second : MeasurePreserving Prod.snd (joint σ a b) μ := by
  refine ⟨measurable_snd,?_⟩
  rw [joint,Measure.map_map measurable_snd d.pair.measurable]
  exact d.right.map_eq

theorem restrict_pair {S : Set X} (hs : MeasurableSet S) :
    MeasurePreserving (fun w => (a w,b w)) (σ.restrict (a ⁻¹' S))
      ((joint σ a b).restrict (S ×ˢ univ)) := by
  refine ⟨d.pair.measurable,?_⟩
  rw [joint,Measure.restrict_map d.pair.measurable (hs.prod MeasurableSet.univ)]
  have he : (fun w => (a w,b w)) ⁻¹' (S ×ˢ (univ : Set X)) = a ⁻¹' S := by ext; simp
  rw [he]

theorem reweight {S : Set (X × X)} (hs : MeasurableSet S) {f : X × X → ℂ}
    (hf : IntegrableOn f S (joint σ a b)) :
    IntegrableOn (fun p => (derivative σ μ a b p).toReal • f p) S (μ.prod μ) ∧
    (∫ p in S, (derivative σ μ a b p).toReal • f p ∂μ.prod μ) =
      ∫ p in S, f p ∂joint σ a b := by
  haveI := d.sigma
  have he : S.indicator (fun p => (derivative σ μ a b p).toReal • f p) =
      fun p => (derivative σ μ a b p).toReal • S.indicator f p := by
    funext p
    by_cases h : p ∈ S <;> simp [h]
  rw [← integrable_indicator_iff hs,← integral_indicator hs,← integral_indicator hs,he]
  exact ⟨(integrable_rnDeriv_smul_iff d.ac).mpr ((integrable_indicator_iff hs).mpr hf),
    integral_rnDeriv_smul d.ac⟩

theorem finite_test (f : Space μ) {S : Set X} (hs : MeasurableSet S) (ht : μ S < ∞) :
    IntegrableOn (fun x => ∫ y, (derivative σ μ a b (x,y)).toReal • f y ∂μ) S μ ∧
    (∫ x in S, markov d.left d.right f x ∂μ) =
      ∫ x in S, ∫ y, (derivative σ μ a b (x,y)).toReal • f y ∂μ ∂μ := by
  have hp : joint σ a b (S ×ˢ univ) ≠ ∞ := by
    have he : (S ×ˢ (univ : Set X)) = Prod.fst ⁻¹' S := by ext; simp
    rw [he,d.first.measure_preimage hs.nullMeasurableSet]
    exact ht.ne
  have hu := lift_local hp d.second f
  obtain ⟨hi,he⟩ := d.reweight (hs.prod MeasurableSet.univ) hu
  rw [IntegrableOn,← Measure.restrict_prod_eq_prod_univ] at hi
  refine ⟨hi.integral_prod_left,?_⟩
  have hh := (Lp.stronglyMeasurable (markov d.left d.right f)).measurable
  have hj : (∫ x in S, markov d.left d.right f x ∂μ) =
      ∫ w in a ⁻¹' S, markov d.left d.right f (a w) ∂σ := by
    rw [← setIntegral_map hs hh.aestronglyMeasurable d.left.measurable.aemeasurable,d.left.map_eq]
  rw [hj,markov_mass d.left d.right hs ht.ne]
  refine (Enumeration.transfer_integral (d.restrict_pair hs) hu.aestronglyMeasurable).trans ?_
  rw [← he,← Measure.restrict_prod_eq_prod_univ]
  exact integral_prod _ hi

theorem average (f : Space μ) :
    ∀ᵐ x ∂μ, markov d.left d.right f x =
      ∫ y, (derivative σ μ a b (x,y)).toReal • f y ∂μ := by
  refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite ?_
    (fun _ hs ht => (d.finite_test f hs ht).1) (fun _ hs ht => (d.finite_test f hs ht).2)
  intro S _ ht
  exact lift_local ht.ne (MeasurePreserving.id μ) (markov d.left d.right f)

end Density
end Pythagorean.Cross

