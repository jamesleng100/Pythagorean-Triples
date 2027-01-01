import Pythagorean.CodeResidual
import Pythagorean.CrossFinish

/-!
# A countable generating family for each active space

First use the determining algebra in the parameter slot, then
in the input slot. The resulting generators are the averages
of the operators on these events applied to event vectors.
-/

noncomputable section

namespace Pythagorean.Codes

open MeasureTheory MeasurableSpace Filter Set Components Cross ContinuousLinearMap
open scoped InnerProductSpace InnerProduct ComplexConjugate

variable {X : Type} [m : MeasurableSpace X] [StandardBorelSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ]

abbrev Sample (X : Type) [MeasurableSpace X] [StandardBorelSpace X] := ↥(samples X)
abbrev ProbeIndex (X : Type) [MeasurableSpace X] [StandardBorelSpace X] := Sample X × Sample X

theorem sample_integral {f : X → ℂ} (hf : Integrable f μ)
    (ht : ∀ i : Sample X, (∫ x in i.val, f x ∂μ) = 0) :
    ∀ E, MeasurableSet E → (∫ x in E, f x ∂μ) = 0 := by
  have hz : (∫ x, f x ∂μ) = 0 := by
    simpa only [setIntegral_univ] using ht ⟨univ,(samples_algebra X).univ_mem⟩
  refine MeasurableSpace.induction_on_inter (m := m) (C := fun E _ => (∫ x in E, f x ∂μ) = 0)
    samples_generate.symm (samples_pi X) setIntegral_empty (fun E h => ht ⟨E,h⟩) ?_ ?_
  · intro E he ih
    rw [setIntegral_compl he hf,hz,ih,sub_self]
  intro s hd hs ih
  rw [integral_iUnion hs hd hf.integrableOn]
  simp only [ih,tsum_zero]

def test (μ : Measure X) [IsProbabilityMeasure μ] (i : Sample X) :=
  event μ (sample_meas i.property)

theorem sample_zero {v : Space μ} (h : ∀ i, ⟪test μ i,v⟫_ℂ = 0) : v = 0 := by
  have hi := (Lp.memLp v).integrable fact_one_le_two_ennreal.elim
  apply detect
  intro S
  rw [inner_zero_right,event_integral]
  apply sample_integral hi _ S.val S.property
  intro i
  rw [← event_integral (sample_meas i.property)]
  exact h i

variable {π₀ : Measure (Three X)} [IsProbabilityMeasure π₀]
    {b : Position → Measure X} [∀ i, IsProbabilityMeasure (b i)]

def generators (p : Pairs π₀ b) (a : Components.Order) (j : ProbeIndex X) : Space (b a.i) :=
  (expansion p a.outside.swap).block ⟨j.1.val,sample_meas j.1.property⟩ (test (b a.j) j.2)

theorem test_filled (p : Pairs π₀ b) (a : Components.Order) :
    Fills (active (b a.i) (transition π₀ b a))
      (fun j : ProbeIndex X => (expansion p a).block
        ⟨j.1.val,sample_meas j.1.property⟩ (test (b a.k) j.2)) := by
  intro w
  rw [active_orthogonal,← (expansion p a).block_zero_iff]
  constructor
  · intro h j
    rw [← adjoint_inner_right,h,inner_zero_right]
  intro h S
  apply sample_zero
  intro i
  rw [adjoint_inner_right]
  apply inner_eq_zero_symm.mp
  let d := expansion p a
  refine (d.mean S w (test (b a.k) i)).trans ?_
  refine sample_integral (d.integrable w (test (b a.k) i)) ?_ S.val S.property
  intro j
  exact (d.mean ⟨j.val,sample_meas j.property⟩ w (test (b a.k) i)).symm.trans
    (inner_eq_zero_symm.mp (h (j,i)))

theorem active_filled (p : Pairs π₀ b) (a : Components.Order) :
    Fills (tested π₀ b a) (generators p a) := by
  rw [tested,← transition_rev]
  exact test_filled p a.outside.swap

end Pythagorean.Codes

