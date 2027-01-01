import Pythagorean.CrossSignal
import Pythagorean.CrossMatch

/-!
# Simultaneous membership in the column systems

An exact pair along one row gives a nonzero coefficient. The
intertwining identity rules out one test being column-active
and the other perpendicular to the column-active space.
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
variable (s : Crossing μ r c u)
include s

theorem relation_forward (a b : Components.Order) {f g : X → Circle}
    (e : RelationAt (r a.i) b f g) (he : Exact (c b.i) a f) : Exact (c b.j) a g := by
  rcases exact_or_orthogonal s a b.first (h := g) ⟨f,e.reverse⟩ with h|h
  · exact h
  have h₁ := Exact.in_active (s.col_pairs b.i) he
  have p := s.surrounding a.outside.swap b.outside
  have ht := intertwines p.xc p.xd (rectangle s a.outside.swap b.outside)
  unfold vertical at ht
  rw [transition_rev,transition_rev] at ht
  exfalso
  apply relation_signal (s.row_pairs a.i) b e
  filter_upwards [ht] with z hz
  exact (Submodule.mem_orthogonal' _ _).mp h _ (hz.forward _ h₁)

theorem relation_agree (a b : Components.Order) {f g : X → Circle}
    (e : RelationAt (r a.i) b f g) :
    Exact (c b.i) a f ↔ Exact (c b.j) a g :=
  ⟨relation_forward s a b e,relation_forward s a b.first e.reverse⟩

theorem match_agree (a b : Components.Order) {f g h : X → Circle}
    (e : Match (r a.i) b f g h) :
    Exact (c b.i) a f ↔ Exact (c b.j) a g := by
  obtain ⟨hf,hg,hh,z,hz⟩ := e
  have hr : RelationAt (r a.i) b f (fun x => (g x)⁻¹) := by
    refine ⟨hf,hg.inv,fun x => h x / z,hh.div measurable_const,?_⟩
    filter_upwards [hz] with t ht
    symm
    rw [← ht,productAt,← mul_div_assoc,div_eq_iff_eq_mul]
    rw [mul_right_comm (f _) (g _),mul_comm (f _ * h _),inv_mul_cancel_left]
  rw [relation_agree s a b hr]
  exact ⟨fun h => by simpa only [inv_inv] using h.inv,fun h => h.inv⟩

theorem all_agree (a b : Components.Order) {f g h : X → Circle}
    (e : Match (r a.i) b f g h) :
    (Exact (c b.i) a f ↔ Exact (c b.j) a g) ∧ (Exact (c b.i) a f ↔ Exact (c b.k) a h) :=
  ⟨match_agree s a b e,match_agree s a b.swap e.swap⟩

end Pythagorean.Cross

