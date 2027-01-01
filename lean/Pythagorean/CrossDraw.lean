import Pythagorean.CrossCentre
import Pythagorean.CrossShared

/-!
# Independent pairs in the conditional fibre of the shared cell

Each pair is coupled over the shared cell. The individual marginals
are unchanged. This provides the sampling law for products of
operators in the two different directions.
-/

noncomputable section

namespace Pythagorean.Components

open Filter MeasureTheory MeasurableSpace Relative Set

variable {X : Type} [m : MeasurableSpace X]
  {μ : Measure (Three (Three X))} {r c : Position → Measure (Three X)}
  {u : Position → Position → Measure X}
  [IsProbabilityMeasure μ] [∀ i, IsProbabilityMeasure (r i)]
  [∀ k, IsProbabilityMeasure (c k)] [∀ i k, IsProbabilityMeasure (u i k)]

open Cross

namespace Crossing

variable [StandardBorelSpace X] (s : Crossing μ r c u)
include s

theorem pair_draw (a b : Order) :
    ∀ᵐ t ∂μ, ∃ (l : Coupling (u a.j b.i) (u a.k b.i))
      (m' : Coupling (u a.i b.j) (u a.i b.k)),
      MeasurePreserving (fun w => ((entry a.j b.i w,entry a.k b.i w),
        (entry a.i b.j w,entry a.i b.k w)))
        (conditional μ (common_le a.i b.i) t) (l.law.prod m'.law) := by
  have he := (s.col_mp b.i).quasiMeasurePreserving
  have hr := (s.row_mp a.i).quasiMeasurePreserving
  filter_upwards [s.independent_at_cell a.i b.i,
    he.ae (independent_conditional (s.col_pairs b.i a.j a.i a.ij.symm)),
    he.ae (independent_conditional (s.col_pairs b.i a.k a.i a.ik.symm)),
    hr.ae (independent_conditional (s.row_pairs a.i b.j b.i b.ij.symm)),
    hr.ae (independent_conditional (s.row_pairs a.i b.k b.i b.ik.symm))]
      with t ht hx hy hc hd
  refine ⟨couple hx hy,couple hc hd,?_⟩
  rw [show entry (X := X) a.i b.j = b.j.view ∘ row a.i from entry_row _ _,
    show entry (X := X) a.i b.k = b.k.view ∘ row a.i from entry_row _ _]
  exact ((sample_couple hx hy).prod (sample_couple hc hd)).comp ht

open MeasureTheory Filter Set TopologicalSpace ContinuousLinearMap
open scoped InnerProductSpace InnerProduct

variable {A B E H : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A] [CompleteSpace A]
  [NormedAddCommGroup B] [InnerProductSpace ℂ B] [CompleteSpace B]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem independent_pairs (a b : Order) {F : X → B →L[ℂ] A} {G : X → H →L[ℂ] E}
    {K : X → E →L[ℂ] A} {N : X → H →L[ℂ] B}
    (h : ∀ᵐ t ∂μ, Tile (F (entry a.j b.i t)) (G (entry a.k b.i t))
      (K (entry a.i b.j t)) (N (entry a.i b.k t))) :
    IndependentPairs (u a.j b.i) (u a.k b.i) (u a.i b.j) (u a.i b.k) F G K N := by
  obtain ⟨t,⟨l,m',hp⟩,ht⟩ := ((s.pair_draw a b).and (passes (common_le a.i b.i) h)).exists
  exact ⟨l,m',transfer_ae hp ht⟩

end Crossing
end Pythagorean.Components

