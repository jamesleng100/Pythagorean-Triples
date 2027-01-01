import Pythagorean.CrossPath
import Pythagorean.CrossBoundary
import Pythagorean.CrossEdge

/-!
# The two exact operator identities of a conditional crossing
-/

noncomputable section

namespace Pythagorean.Cross

open Filter MeasureTheory MeasurableSpace Relative Set

variable {X : Type} [m : MeasurableSpace X]
  {μ : Measure (Three (Three X))} {r c : Position → Measure (Three X)}
  {u : Position → Position → Measure X}
  [IsProbabilityMeasure μ] [∀ i, IsProbabilityMeasure (r i)]
  [∀ k, IsProbabilityMeasure (c k)] [∀ i k, IsProbabilityMeasure (u i k)]

open scoped InnerProduct
open Components

variable [StandardBorelSpace X]

abbrev horizontal (r : Position → Measure (Three X)) [∀ i, IsProbabilityMeasure (r i)]
    (u : Position → Position → Measure X) (j : Position) (b : Components.Order) :=
  transition (r j) (u j) b

abbrev vertical (c : Position → Measure (Three X)) [∀ k, IsProbabilityMeasure (c k)]
    (u : Position → Position → Measure X) (l : Position) (a : Components.Order) :=
  transition (c l) (fun i => u i l) a

variable (s : Crossing μ r c u)
include s

theorem diagonal_path (a b : Components.Order) :
    ∀ᵐ t ∂μ, ∀ v,
      horizontal r u a.j b (entry a.j b.i t) (vertical c u b.k a (entry a.i b.k t) v) =
      vertical c u b.j a (entry a.i b.j t) (horizontal r u a.k b (entry a.k b.i t) v) := by
  filter_upwards [s.row_inside a.ij b.i,s.col_inside a.i b.ik,s.row_inside a.ik b.i,
    s.col_inside a.i b.ij,s.row_and_column a.ij b.i b.k,s.row_and_column a.ik b.i b.j,
    (s.row_mp a.j).quasiMeasurePreserving.ae (actual (s.row_pairs a.j) b),
    (s.row_mp a.k).quasiMeasurePreserving.ae (actual (s.row_pairs a.k) b),
    (s.col_mp b.j).quasiMeasurePreserving.ae (actual (s.col_pairs b.j) a),
    (s.col_mp b.k).quasiMeasurePreserving.ae (actual (s.col_pairs b.k) a)]
    with t hp ht hp' ht' h h' f g k n v
  obtain ⟨fa,fb,hf⟩ := f
  obtain ⟨ge,gf,hg⟩ := g
  obtain ⟨ka,ke,hk⟩ := k
  obtain ⟨nb,nf,hn⟩ := n
  simp only [cell] at hf hg
  unfold horizontal vertical entry
  rw [hf,hg,hk,hn]
  exact path_equal hp ht fa fb nb nf hp' ht' gf ge ke ka
    (funext (cell a.j b.k)) (funext (cell a.k b.j)) (funext (cell a.j b.j))
    (funext (cell a.k b.k)) h h' v

theorem rectangle (a b : Components.Order) :
    ∀ᵐ t ∂μ, Tile (horizontal r u a.j b (entry a.j b.i t))
      (horizontal r u a.k b (entry a.k b.i t)) (vertical c u b.j a (entry a.i b.j t))
      (vertical c u b.k a (entry a.i b.k t)) := by
  filter_upwards [diagonal_path s a b,diagonal_path s a b.swap] with t ht ht'
  refine ⟨ht,?_⟩
  unfold horizontal at ht' ⊢
  rw [reverse_at,reverse_at] at ht'
  exact ht'

end Pythagorean.Cross

