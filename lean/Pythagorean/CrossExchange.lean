import Pythagorean.CrossExpansion
import Pythagorean.CrossProjection

/-!
# Exchanging the parameter and one of the tests

Use indicators for both tests. The equality amounts to computing
the integral of the remaining test over the same rectangle.
-/

noncomputable section

namespace Pythagorean.Components.Order

abbrev outside (a : Order) : Order := ⟨a.k,a.j,a.i,a.jk.symm,a.ik.symm,a.ij.symm⟩

end Pythagorean.Components.Order

namespace Pythagorean.Cross

open MeasureTheory ProbabilityTheory Filter Set Components MeasurableSpace
open scoped InnerProductSpace InnerProduct ComplexConjugate ProbabilityTheory

variable {X : Type} [m : MeasurableSpace X] [StandardBorelSpace X]
  {π₀ : Measure (Three X)} [IsProbabilityMeasure π₀]
  {b : Position → Measure X} [∀ i, IsProbabilityMeasure (b i)]

theorem cut_pair (p : Pairs π₀ b) (a : Components.Order) (u : Space (b a.j))
    (R : Events X) (S : Events X) :
    (∫ x in R.val, ⟪u,transition π₀ b a x (event (b a.k) S.property)⟫_ℂ ∂b a.i) =
      ∫ t in (a.i.view ⁻¹' R.val) ∩ (a.k.view ⁻¹' S.val), conj (u (a.j.view t)) ∂π₀ := by
  rw [← (expansion p a).mean R]
  change ⟪u,block _ _ _ _⟫_ℂ = _
  rw [block_inner,← setIntegral_indicator ((view_meas a.k) S.property)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae
    ((p.marginal a.k).quasiMeasurePreserving.ae (event_apply S.property))] with t ht
  by_cases h : a.k.view t ∈ S.val <;> simp [coeff,ht,h]

theorem exchange (p : Pairs π₀ b) (a : Components.Order) (u : Space (b a.j))
    (R : Events X) (S : Events X) :
    (∫ x in R.val, ⟪u,transition π₀ b a x (event (b a.k) S.property)⟫_ℂ ∂b a.i) =
      ⟪u,(expansion p a.outside).block S (event (b a.i) R.property)⟫_ℂ := by
  have h := cut_pair p a.outside u S R
  rw [cut_pair p a u R S,inter_comm]
  exact h.symm.trans ((expansion p a.outside).mean S u (event (b a.i) R.property)).symm

end Pythagorean.Cross

