import Pythagorean.CrossCommon
import Pythagorean.CrossOrthogonal
import Pythagorean.CrossProduce
import Pythagorean.CrossRectangle

/-!
# The two ratios define a common exact line

The two ratios attached to a cell agree and depend on separate
directions given that cell. Their common value depends only on it.
-/

noncomputable section

namespace Pythagorean.Cross

open Filter MeasureTheory MeasurableSpace Relative Set

variable {X : Type} [m : MeasurableSpace X]
  {μ : Measure (Three (Three X))} {r c : Position → Measure (Three X)}
  {u : Position → Position → Measure X}
  [IsProbabilityMeasure μ] [∀ i, IsProbabilityMeasure (r i)]
  [∀ k, IsProbabilityMeasure (c k)] [∀ i k, IsProbabilityMeasure (u i k)]

open Components Lines
open scoped InnerProduct InnerProductSpace

variable [StandardBorelSpace X]

def RelationAt (π₀ : Measure (Three X)) (a : Components.Order) (h χ : X → Circle) : Prop :=
  Measurable h ∧ Measurable χ ∧ ∃ θ : X → Circle, Measurable θ ∧
    ∀ᵐ w ∂π₀, χ (a.j.view w) = h (a.i.view w) * θ (a.k.view w)

def Exact (π₀ : Measure (Three X)) (a : Components.Order) (h : X → Circle) : Prop :=
  ∃ χ, RelationAt π₀ a h χ

def Linked (π₀ π₁ : Measure (Three X)) (a b : Components.Order) (χ : X → Circle) : Prop :=
  ∃ h, RelationAt π₀ a h χ ∧ Exact π₁ b h

variable (s : Crossing μ r c u)
include s

theorem common_link (a b : Components.Order) {χ ψ θ τ : X → Circle}
    (hχ : Measurable χ) (hψ : Measurable ψ) (hθ : Measurable θ) (hτ : Measurable τ)
    (he : ∀ᵐ t ∂μ, χ (entry a.j b.i t) * τ (entry a.i b.k t) =
      ψ (entry a.i b.j t) * θ (entry a.k b.i t)) :
    Linked (c b.i) (r a.i) a b χ := by
  let f (w : Three X) := χ (a.j.view w) / θ (a.k.view w)
  let g (w : Three X) := ψ (b.j.view w) / τ (b.k.view w)
  have hf : Measurable f := (hχ.comp (view_meas a.j)).div (hθ.comp (view_meas a.k))
  have he' : ∀ᵐ t ∂μ, f (b.i.view t) = g (row a.i t) := by
    filter_upwards [he] with t ht
    unfold f g
    rw [cell,cell,div_eq_div_iff_mul_eq_mul]
    exact ht
  obtain ⟨h,hh,h₁,h₂⟩ := s.common_centre a.i b.i hf he'
  exact ⟨h,⟨hh,hχ,θ,hθ,h₁.mono fun _ ht => div_eq_iff_eq_mul.mp ht⟩,
    ψ,hh,hψ,τ,hτ,h₂.mono fun _ ht => div_eq_iff_eq_mul.mp ht⟩

theorem first_vanish (a b : Components.Order) {v : Space (u a.j b.i)}
    (hv : ∀ χ : X → Circle, ∀ hχ : Measurable χ, Linked (c b.i) (r a.i) a b χ →
      ⟪circ (u a.j b.i) hχ,v⟫_ℂ = 0) :
    ∀ᵐ z ∂u a.j b.k, ∀ w, Produces μ (u a.j b.i) (entry a.j b.i) (entry a.k b.i)
      (entry a.i b.j) (entry a.i b.k) (horizontal r u a.j b) w →
      ⟪w,horizontal r u a.j b.outside z v⟫_ℂ = 0 := by
  apply simultaneous_on (V := {w | Produces μ (u a.j b.i) (entry a.j b.i) (entry a.k b.i)
    (entry a.i b.j) (entry a.i b.k) (horizontal r u a.j b) w})
    (p := fun z w => ⟪w,horizontal r u a.j b.outside z v⟫_ℂ = 0)
  · exact fun _ => isClosed_eq (continuous_id.inner continuous_const) continuous_const
  intro w hw
  obtain ⟨w',χ,ψ,θ,τ,hχ,hψ,hθ,hτ,h₁,h₂⟩ := hw
  exact exchange_orthogonal (s.row_pairs a.j) b hχ h₁
    (hv χ hχ (common_link s a b hχ hψ hθ hτ h₂))

end Pythagorean.Cross

