import Pythagorean.CrossPhases
import Pythagorean.CrossDiagonal
import Pythagorean.CrossBlock

/-!
# Vectors producing compatible phases span the intersection

State the conclusion back in the ambient spaces. The criterion
for membership in the testing family makes no reference to
compressed operators or the choice of an eigenbasis.
-/

noncomputable section

namespace Pythagorean.Cross

open MeasureTheory Filter Set TopologicalSpace ContinuousLinearMap
open scoped InnerProductSpace InnerProduct

variable {A B E H : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A] [CompleteSpace A]
  [NormedAddCommGroup B] [InnerProductSpace ℂ B] [CompleteSpace B]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable {X : Type} [MeasurableSpace X]
  {μ ν κ ρ : Measure X} {F : X → B →L[ℂ] A} {G : X → H →L[ℂ] E}
  {K : X → E →L[ℂ] A} {N : X → H →L[ℂ] B}


variable {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [StandardBorelSpace X]
  {σ : Measure Ω} [IsProbabilityMeasure σ] [IsProbabilityMeasure μ]
  [IsProbabilityMeasure ν] [IsProbabilityMeasure κ] [IsProbabilityMeasure ρ]
  {x y c d : Ω → X}

open Lines

def Produces (σ : Measure Ω) (μ : Measure X) (x y c d : Ω → X) (F : X → B →L[ℂ] A)
    (u : A) : Prop :=
  ∃ (v : B) (χ ψ θ τ : X → Circle), Measurable χ ∧ Measurable ψ ∧ Measurable θ ∧ Measurable τ ∧
    (∀ᵐ i ∂μ, ((F i)†) u = (χ i:ℂ) • v) ∧
    ∀ᵐ t ∂σ, χ (x t) * τ (d t) = ψ (c t) * θ (y t)

theorem phase_from_compression {V : Submodule ℂ B} {W : Submodule ℂ A}
    [CompleteSpace V] [CompleteSpace W] {χ : X → Circle} {u : W} {v : V}
    (h : ∀ᵐ i ∂μ, Reduces V W (F i))
    (h' : ∀ᵐ i ∂μ, ((compress V W (F i))†) u = (χ i:ℂ) • v) :
    ∀ᵐ i ∂μ, ((F i)†) (u:A) = (χ i:ℂ) • (v:B) := by
  filter_upwards [h,h'] with i hi hi'
  rw [compress_adjoint] at hi'
  rw [← hi.adjoint.compress_apply u,hi']
  rfl

variable [SecondCountableTopology A] [SecondCountableTopology B]
  [SecondCountableTopology E] [SecondCountableTopology H]

set_option maxHeartbeats 1200000 in
theorem produces_total (p : Around σ μ ν κ ρ x y c d)
    (ht : ∀ᵐ t ∂σ, Tile (F (x t)) (G (y t)) (K (c t)) (N (d t)))
    (hi : IndependentPairs μ ν κ ρ (edge μ κ ρ F K N) (edge ν κ ρ G (rev K) (rev N))
      (columnEdge κ μ ν K F G) (columnEdge ρ μ ν N (rev F) (rev G)))
    (a : Expansion μ F) (b : Expansion κ K) (g : Expansion ν G) (n : Expansion ρ N)
    {w : A} (hw : w ∈ overlap μ κ F K)
    (he : ∀ u, Produces σ μ x y c d F u → ⟪u,w⟫_ℂ = 0) : w = 0 := by
  let a' : Expansion μ (edge μ κ ρ F K N) := a.compress _ _
  let b' : Expansion κ (columnEdge κ μ ν K F G) := b.compress _ _
  let g' : Expansion ν (edge ν κ ρ G (rev K) (rev N)) := g.compress _ _
  let n' : Expansion ρ (columnEdge ρ μ ν N (rev F) (rev G)) := n.compress _ _
  suffices (⟨w,hw⟩ : overlap μ κ F K) = 0 by exact congrArg Subtype.val this
  refine integrated_total a' b' (square_products p ht hi) (row_fixed p ht) ?_
  intro u hu
  by_cases hn : u = 0
  · rw [hn,inner_zero_right]
  have hg := row_fixed (K := rev K) (N := rev N) p.flip (ht.mono fun _ t => t.flip)
  obtain ⟨v,χ,ψ,θ,τ,hχ,hψ,hθ,hτ,hv,hh⟩ := joint_relation p (compress_tile p ht)
    a' b' g' n' (row_fixed p ht) (fixed_reverse_row p ht) (column_fixed p ht)
    (fixed_reverse_column p ht) hg hn hu
  apply inner_eq_zero_symm.mp
  exact he u ⟨v,χ,ψ,θ,τ,hχ,hψ,hθ,hτ,phase_from_compression (reduce_row p ht) hv,hh⟩

end Pythagorean.Cross

