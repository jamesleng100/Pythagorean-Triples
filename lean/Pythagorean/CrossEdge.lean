import Pythagorean.CrossOrder
import Pythagorean.CrossSample
import Pythagorean.CrossL2

/-!
# The Markov operator of a pair after fixing the third coordinate

A diagonal triple gives a section of every coordinate map. The
conditional kernel is constant on every fibre of this coordinate
as a function on the ambient space.
-/

noncomputable section

namespace Pythagorean.Cross

open MeasureTheory ProbabilityTheory Filter Set Components MeasurableSpace
open scoped InnerProductSpace InnerProduct ComplexConjugate ProbabilityTheory

variable {X : Type} [m : MeasurableSpace X] [StandardBorelSpace X]
  {π₀ : Measure (Three X)} [IsProbabilityMeasure π₀]
  {b : Position → Measure X} [∀ i, IsProbabilityMeasure (b i)]

abbrev slice (π₀ : Measure (Three X)) [IsProbabilityMeasure π₀] (i : Position) (x : X) :=
  conditional π₀ (axis_le i) (x,x,x)

theorem slice_at (π₀ : Measure (Three X)) [IsProbabilityMeasure π₀] (i : Position) (t : Three X) :
    slice π₀ i (i.view t) = conditional π₀ (axis_le i) t := by
  apply Components.ext
  intro A ha
  obtain ⟨g,_,hg⟩ := (mass_meas (μ := π₀) (axis_le i) (sample_meas ha)).exists_eq_measurable_comp
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  have hh (z : Three X) : (conditional π₀ (axis_le i) z).real A = g (i.view z) := congrFun hg z
  change (conditional π₀ (axis_le i) (i.view t,i.view t,i.view t)).real A = (conditional π₀ (axis_le i) t).real A
  rw [hh,hh]
  cases i <;> rfl

def transition (π₀ : Measure (Three X)) [IsProbabilityMeasure π₀]
    (b : Position → Measure X) (a : Components.Order) (x : X) : Space (b a.k) →L[ℂ] Space (b a.j) := by
  classical
  exact if h : MeasurePreserving a.j.view (slice π₀ a.i x) (b a.j) ∧
      MeasurePreserving a.k.view (slice π₀ a.i x) (b a.k) then markov h.1 h.2 else 0

theorem actual (p : Pairs π₀ b) (a : Components.Order) :
    ∀ᵐ t ∂π₀, ∃ (h₁ : MeasurePreserving a.j.view (conditional π₀ (axis_le a.i) t) (b a.j))
      (h₂ : MeasurePreserving a.k.view (conditional π₀ (axis_le a.i) t) (b a.k)),
      transition π₀ b a (a.i.view t) = markov h₁ h₂ := by
  filter_upwards [independent_conditional (p a.j a.i a.ij.symm),
    independent_conditional (p a.k a.i a.ik.symm)] with t ht hu
  refine ⟨ht,hu,?_⟩
  unfold transition
  simp only [slice_at,dif_pos (And.intro ht hu)]

theorem reverse_at (π₀ : Measure (Three X)) [IsProbabilityMeasure π₀]
    (b : Position → Measure X) (a : Components.Order) (x : X) :
    transition π₀ b a.swap x = (transition π₀ b a x)† := by
  unfold transition
  simp only [Components.Order.swap]
  split_ifs with h h' h'
  · exact (markov_adjoint h.2 h.1).symm
  · exact (h' h.symm).elim
  · exact (h h'.symm).elim
  exact (map_zero _).symm

theorem edge_pairing (p : Pairs π₀ b) (a : Components.Order) (u : Space (b a.j)) (v : Space (b a.k)) :
    (fun t => ⟪u,transition π₀ b a (a.i.view t) v⟫_ℂ) =ᵐ[π₀]
      π₀[coeff a.j.view a.k.view u v | axis X a.i] := by
  have hi := coeff_integrable (p.marginal a.j) (p.marginal a.k) u v
  refine EventuallyEq.trans ?_ (condExp_ae_eq_integral_condExpKernel (axis_le a.i) hi).symm
  filter_upwards [actual p a] with t ht
  obtain ⟨h₁,h₂,he⟩ := ht
  rw [he,markov_coefficient,value]

end Pythagorean.Cross

