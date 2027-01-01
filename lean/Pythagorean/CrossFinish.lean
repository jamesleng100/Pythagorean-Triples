import Pythagorean.CrossSpan
import Pythagorean.CrossFactor

/-!
# The active intersection at the shared cell

The intersection is tested by phases which are exact for both
laws. All assertions are about one crossing of probability laws.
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

variable [StandardBorelSpace X]

abbrev tested (π₀ : Measure (Three X)) [IsProbabilityMeasure π₀] (b : Position → Measure X)
    (a : Components.Order) := active (b a.k) (rev (transition π₀ b a.outside))

theorem transition_rev (π₀ : Measure (Three X)) [IsProbabilityMeasure π₀]
    (b : Position → Measure X) (a : Components.Order) :
    transition π₀ b a.swap = rev (transition π₀ b a) := funext (reverse_at π₀ b a)

theorem linked_vanish {π₀ π₁ : Measure (Three X)} [IsProbabilityMeasure π₀]
    {d : Position → Measure X} [∀ i, IsProbabilityMeasure (d i)]
    (p : Pairs π₀ d) (a b : Components.Order) {w : Space (d a.i)}
    (hw : ∀ h : X → Circle, ∀ hh : Measurable h, Exact π₀ a h → Exact π₁ b h →
      ⟪circ (d a.i) hh,w⟫_ℂ = 0) :
    ∀ᵐ z ∂d a.k, ∀ χ : X → Circle, ∀ hχ : Measurable χ, Linked π₀ π₁ a b χ →
      ⟪circ (d a.j) hχ,transition π₀ d a.outside z w⟫_ℂ = 0 := by
  let V := {v : Space (d a.j) | ∃ χ : X → Circle, ∃ hχ : Measurable χ,
    Linked π₀ π₁ a b χ ∧ v = circ (d a.j) hχ}
  have ht : ∀ᵐ z ∂d a.k, ∀ v ∈ V, ⟪v,transition π₀ d a.outside z w⟫_ℂ = 0 := by
    apply simultaneous_on (p := fun z v => ⟪v,transition π₀ d a.outside z w⟫_ℂ = 0)
    · exact fun _ => isClosed_eq (continuous_id.inner continuous_const) continuous_const
    rintro _ ⟨χ,hχ,⟨h,he,he'⟩,rfl⟩
    exact relation_orthogonal p a he (hw h he.1 ⟨χ,he⟩ he')
  filter_upwards [ht] with z hz χ hχ hh
  exact hz _ ⟨χ,hχ,hh,rfl⟩

variable (s : Crossing μ r c u)
include s

set_option maxHeartbeats 1100000 in
theorem intersection_total (a b : Components.Order) {w : Space (u a.i b.i)}
    (h₁ : w ∈ tested (r a.i) (u a.i) b)
    (h₂ : w ∈ tested (c b.i) (fun i => u i b.i) a)
    (hw : ∀ h : X → Circle, ∀ hh : Measurable h, Exact (c b.i) a h → Exact (r a.i) b h →
      ⟪circ (u a.i b.i) hh,w⟫_ℂ = 0) : w = 0 := by
  have p := s.surrounding a.outside b.outside.swap
  have ht := reduce_column p (rectangle s a.outside b.outside.swap)
  unfold horizontal at ht
  rw [transition_rev,transition_rev] at ht
  unfold tested at h₂
  refine active_kill (F := vertical c u b.i a.outside) h₂ ?_
  filter_upwards [ht,linked_vanish (π₁ := r a.i) (s.col_pairs b.i) a b hw] with z hz hv
  have hg := hz.forward w ⟨h₁,h₂⟩
  exact linked_total s a b hg.1 hg.2 hv

theorem intersection_commutes (a b : Components.Order) :
    Commute (tested (r a.i) (u a.i) b).starProjection
      (tested (c b.i) (fun i => u i b.i) a).starProjection := by
  have p := s.surrounding a.outside.swap b.outside.swap
  have ht := active_commute (intertwines p.xc p.xd (rectangle s a.outside.swap b.outside.swap))
  unfold horizontal vertical at ht
  rw [transition_rev,transition_rev] at ht
  exact ht

end Pythagorean.Cross

