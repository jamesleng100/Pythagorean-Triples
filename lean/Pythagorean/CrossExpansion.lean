import Pythagorean.CrossBlock
import Pythagorean.CrossEdge
import Pythagorean.CrossLift

/-!
# Compact averages of the actual conditional operators
-/

noncomputable section

namespace Pythagorean.Cross

open MeasureTheory ProbabilityTheory Filter Set Components MeasurableSpace
open scoped InnerProductSpace InnerProduct ComplexConjugate ProbabilityTheory

variable {X : Type} [m : MeasurableSpace X] [StandardBorelSpace X]
  {π₀ : Measure (Three X)} [IsProbabilityMeasure π₀]
  {b : Position → Measure X} [∀ i, IsProbabilityMeasure (b i)]

theorem expectation_down {Y : Type} [MeasurableSpace Y] [StandardBorelSpace Y]
    {μ : Measure X} [IsProbabilityMeasure μ] {ν : Measure Y} {π : X → Y}
    (hp : MeasurePreserving π μ ν) {f : X → ℂ} {g : Y → ℂ}
    (hi : Integrable f μ) (hg : (g ∘ π) =ᵐ[μ] μ[f | (inferInstance : MeasurableSpace Y).comap π]) :
    Integrable g ν ∧ ∀ S, MeasurableSet S →
      (∫ y in S, g y ∂ν) = ∫ x in π ⁻¹' S, f x ∂μ := by
  let U := (inferInstance : MeasurableSpace Y).comap π
  letI : MeasurableSpace X := m
  have hm : Measurable[U,inferInstance] (μ[f | U]) := stronglyMeasurable_condExp.measurable
  obtain ⟨h,hh,he⟩ := hm.exists_eq_measurable_comp
  have hh' : Integrable h ν := by
    rw [← hp.map_eq]
    exact (integrable_map_measure hh.aestronglyMeasurable hp.measurable.aemeasurable).mpr
      (he ▸ (show Integrable (μ[f | U]) μ from integrable_condExp))
  have he' : g =ᵐ[ν] h := transfer_ae hp (hg.trans (EventuallyEq.of_eq he))
  refine ⟨hh'.congr he'.symm,?_⟩
  intro S hs
  rw [integral_congr_ae (ae_restrict_of_ae he'),← hp.map_eq,
    setIntegral_map hs hh.aestronglyMeasurable hp.measurable.aemeasurable]
  change (∫ x in π ⁻¹' S, (h ∘ π) x ∂μ) = _
  rw [← he]
  exact setIntegral_condExp hp.measurable.comap_le hi ⟨S,hs,rfl⟩

def expansion (p : Pairs π₀ b) (a : Components.Order) :
    Expansion (b a.i) (transition π₀ b a) where
  block S := block (p.marginal a.j) (p.marginal a.k) ((view_meas a.i) S.property)
  compact S := block_compact (p.marginal a.j) (p.marginal a.k) (p a.j a.k a.jk)
    ((view_meas a.i) S.property)
  mean S u v := by
    rw [block_inner]
    exact ((expectation_down (g := fun x => ⟪u,transition π₀ b a x v⟫_ℂ) (p.marginal a.i)
      (coeff_integrable (p.marginal a.j) (p.marginal a.k) u v) (edge_pairing p a u v)).2
      S.val S.property).symm
  integrable u v :=
    (expectation_down (g := fun x => ⟪u,transition π₀ b a x v⟫_ℂ) (p.marginal a.i)
      (coeff_integrable (p.marginal a.j) (p.marginal a.k) u v) (edge_pairing p a u v)).1

end Pythagorean.Cross

