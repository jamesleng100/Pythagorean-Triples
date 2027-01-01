import Pythagorean.CrossLink

/-!
# The phases on one edge span the active intersection there

The change of parameter is essential. The new operator has the
original parameter in its input slot, and so tests any vector
orthogonal to every phase of a compatible pair of relations.
-/

noncomputable section

namespace Pythagorean.Cross

open Filter MeasureTheory MeasurableSpace Relative Set

variable {X : Type} [m : MeasurableSpace X]
  {μ : Measure (Three (Three X))} {r c : Position → Measure (Three X)}
  {u : Position → Position → Measure X}
  [IsProbabilityMeasure μ] [∀ i, IsProbabilityMeasure (r i)]
  [∀ k, IsProbabilityMeasure (c k)] [∀ i k, IsProbabilityMeasure (u i k)]

open Components Lines ContinuousLinearMap
open scoped InnerProduct InnerProductSpace

theorem active_kill {A B : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A] [CompleteSpace A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B] [CompleteSpace B]
    {ν : Measure X} {F : X → B →L[ℂ] A} {v : B}
    (hv : v ∈ active ν (rev F)) (h : ∀ᵐ z ∂ν, F z v = 0) : v = 0 := by
  have hs : v ∈ silent ν (rev F) := by
    change ∀ᵐ z ∂ν, (((F z)†)†) v = 0
    simpa only [adjoint_adjoint] using h
  exact (inner_self_eq_zero (𝕜 := ℂ)).mp (((silent ν (rev F)).mem_orthogonal v).mp hv v hs)

variable [StandardBorelSpace X] (s : Crossing μ r c u)
include s

set_option maxHeartbeats 1400000 in
theorem producer_test (a b : Components.Order) {w : Space (u a.j b.j)}
    (h₁ : w ∈ active (u a.j b.i) (horizontal r u a.j b))
    (h₂ : w ∈ active (u a.i b.j) (vertical c u b.j a))
    (he : ∀ v, Produces μ (u a.j b.i) (entry a.j b.i) (entry a.k b.i)
      (entry a.i b.j) (entry a.i b.k) (horizontal r u a.j b) v → ⟪v,w⟫_ℂ = 0) :
    w = 0 := by
  have p := s.surrounding a b
  have ht := rectangle s a b
  exact produces_total p ht (s.independent_pairs a b (compress_tile p ht))
    (expansion (s.row_pairs a.j) b) (expansion (s.col_pairs b.j) a)
    (expansion (s.row_pairs a.k) b) (expansion (s.col_pairs b.k) a)
    (w := w) ⟨h₁,h₂⟩ he

set_option maxHeartbeats 900000 in
theorem linked_total (a b : Components.Order) {v : Space (u a.j b.i)}
    (h₁ : v ∈ active (u a.j b.k) (rev (horizontal r u a.j b.outside)))
    (h₂ : v ∈ active (u a.k b.i) (vertical c u b.i a.outside))
    (hv : ∀ χ : X → Circle, ∀ hχ : Measurable χ, Linked (c b.i) (r a.i) a b χ →
      ⟪circ (u a.j b.i) hχ,v⟫_ℂ = 0) : v = 0 := by
  have hc : v ∈ active (u a.i b.i) (vertical c u b.i a) := by
    rw [vertical,active_exchange (s.col_pairs b.i) a]
    exact h₂
  have p := s.surrounding a b.outside
  have ht := intertwines p.xc p.xd (rectangle s a b.outside)
  refine active_kill (F := horizontal r u a.j b.outside) h₁ ?_
  filter_upwards [first_vanish s a b hv,ht,
    range_active (u a.j b.k) (horizontal r u a.j b.outside)] with z hz ht' hr
  refine producer_test s a b ?_ (ht'.forward v hc) hz
  rw [horizontal,active_exchange (s.row_pairs a.j) b]
  exact hr v

end Pythagorean.Cross

