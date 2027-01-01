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
  {λ₀ : Measure (Three X)} [IsProbabilityMeasure λ₀]
  {b : Position → Measure X} [∀ i, IsProbabilityMeasure (b i)]

abbrev slice (λ₀ : Measure (Three X)) [IsProbabilityMeasure λ₀] (i : Position) (x : X) :=
  conditional λ₀ (axis_le i) (x,x,x)

theorem slice_at (λ₀ : Measure (Three X)) [IsProbabilityMeasure λ₀] (i : Position) (t : Three X) :
    slice λ₀ i (i.view t) = conditional λ₀ (axis_le i) t := by
  apply Components.ext
  intro A ha
  obtain ⟨g,_,hg⟩ := (mass_meas (μ := λ₀) (axis_le i) (sample_meas ha)).exists_eq_measurable_comp
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  have hh (z : Three X) : (conditional λ₀ (axis_le i) z).real A = g (i.view z) := congrFun hg z
  change (conditional λ₀ (axis_le i) (i.view t,i.view t,i.view t)).real A = (conditional λ₀ (axis_le i) t).real A
  rw [hh,hh]
  cases i <;> rfl

def transition (λ₀ : Measure (Three X)) [IsProbabilityMeasure λ₀]
    (b : Position → Measure X) (a : Components.Order) (x : X) : Space (b a.k) →L[ℂ] Space (b a.j) := by
  classical
  exact if h : MeasurePreserving a.j.view (slice λ₀ a.i x) (b a.j) ∧
      MeasurePreserving a.k.view (slice λ₀ a.i x) (b a.k) then markov h.1 h.2 else 0

theorem actual (p : Pairs λ₀ b) (a : Components.Order) :
    ∀ᵐ t ∂λ₀, ∃ (h₁ : MeasurePreserving a.j.view (conditional λ₀ (axis_le a.i) t) (b a.j))
      (h₂ : MeasurePreserving a.k.view (conditional λ₀ (axis_le a.i) t) (b a.k)),
      transition λ₀ b a (a.i.view t) = markov h₁ h₂ := by
  filter_upwards [independent_conditional (p a.j a.i a.ij.symm),
    independent_conditional (p a.k a.i a.ik.symm)] with t ht hu
  refine ⟨ht,hu,?_⟩
  unfold transition
  simp only [slice_at,dif_pos (And.intro ht hu)]

theorem reverse_at (λ₀ : Measure (Three X)) [IsProbabilityMeasure λ₀]
    (b : Position → Measure X) (a : Components.Order) (x : X) :
    transition λ₀ b a.swap x = (transition λ₀ b a x)† := by
  unfold transition
  simp only [Components.Order.swap]
  split_ifs with h h' h'
  · exact (markov_adjoint h.2 h.1).symm
  · exact (h' h.symm).elim
  · exact (h h'.symm).elim
  exact (map_zero _).symm

theorem edge_pairing (p : Pairs λ₀ b) (a : Components.Order) (u : Space (b a.j)) (v : Space (b a.k)) :
    (fun t => ⟪u,transition λ₀ b a (a.i.view t) v⟫_ℂ) =ᵐ[λ₀]
      λ₀[coeff a.j.view a.k.view u v | axis X a.i] := by
  have hi := coeff_integrable (p.marginal a.j) (p.marginal a.k) u v
  refine EventuallyEq.trans ?_ (condExp_ae_eq_integral_condExpKernel (axis_le a.i) hi).symm
  filter_upwards [actual p a] with t ht
  obtain ⟨h₁,h₂,he⟩ := ht
  rw [he,markov_coefficient,value]

end Pythagorean.Cross

