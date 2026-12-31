import Pythagorean.GenericPlane
import Pythagorean.AxisClosure
import Pythagorean.FinitePowers

/-!
# Field arrays along one lattice axis

The uniform bound is expressed as an exponent C which suffices to
make every addition separable. The zero tuple is empty.
-/

noncomputable section

namespace Pythagorean.Faces

open Set Filter

variable {E : Type} [Field E] {k : Subfield E} {p C : ℕ}

structure AxisSystem (k : Subfield E) (p C : ℕ) where
  Z : Axis → Set E
  zero : Z 0 = ∅
  neg : ∀ u, Z (-u) = Z u
  finite : ∀ u, (Z u).Finite
  add : ∀ u v, Delay p C (hull k (Z u ∪ Z v)) (Z (u+v))
  pair_rank : ∀ {u v}, Lin2 u v →
    (geom k).eRk (Z u) + (geom k).eRk (Z v) ≤ (geom k).eRk (Z u ∪ Z v)
  triple_rank : ∀ {u v w}, Lin3 u v w →
    (geom k).eRk (Z u ∪ Z v) + (geom k).eRk (Z w) ≤ (geom k).eRk (Z u ∪ Z v ∪ Z w)

namespace AxisSystem

variable (d : AxisSystem k p C) {u v w : Axis}

def A (u : Axis) := closureOver k (d.Z u)
def AB (u v : Axis) := closureOver k (d.Z u ∪ d.Z v)
def B (u : Axis) := sep (hull k (d.Z u))

theorem A_neg (u : Axis) : d.A (-u) = d.A u := by simp only [A,d.neg]
theorem B_neg (u : Axis) : d.B (-u) = d.B u := by simp only [B,d.neg]

theorem base_B (u : Axis) : k ≤ d.B u := base_le_hull.trans (le_sep _)
theorem subset_B (u : Axis) : d.Z u ⊆ d.B u := fun _ h => le_sep _ (subset_hull h)
theorem B_A (u : Axis) : d.B u ≤ (d.A u).toSubfield := sep_le_constants _
theorem A_AB (u v : Axis) : d.A u ≤ d.AB u v := closure_mono subset_union_left
theorem A_AB' (u v : Axis) : d.A v ≤ d.AB u v := closure_mono subset_union_right

theorem pair [IsAlgClosed k] (h : Lin2 u v) : (d.A u).LinearDisjoint (d.A v) :=
  closure_disjoint (d.finite u) (d.finite v) (d.pair_rank h)

theorem triple [IsAlgClosed k] (h : Lin3 u v w) : (d.AB u v).LinearDisjoint (d.A w) :=
  closure_disjoint ((d.finite u).union (d.finite v)) (d.finite w) (d.triple_rank h)

theorem generic_disjoint [IsAlgClosed k] (u : Axis) :
    ∀ᶠ v in directions, (d.A u).LinearDisjoint (d.A v) := by
  by_cases hu : u = 0
  · refine Eventually.of_forall fun v => closure_disjoint (d.finite _) (d.finite _) ?_
    simp [hu,d.zero]
  exact (generic_pair hu).mono fun _ h => d.pair h

variable [Fact p.Prime] [CharP E p]

def shifted (d : AxisSystem k p C) (u : Axis) := powered p C (d.B u)
def lower (d : AxisSystem k p C) (u : Axis) := powered p (C+C) (d.B u)

theorem sum_delay (u v : Axis) : d.shifted (u+v) ≤ sc (d.B u) (d.B v) := by
  have h : hull k (d.Z u ∪ d.Z v) ≤ hull (d.B u) (d.B v : Set E) :=
    hull_le ((d.base_B _).trans base_le_hull)
      (union_subset (fun _ h => base_le_hull (d.subset_B _ h))
        fun _ h => subset_hull (d.subset_B _ h))
  exact ((d.add u v).powered base_le_hull).trans (sep_mono h)

theorem pure_shifted (u : Axis) : Pure p (d.shifted u) (d.A u) :=
  (constants_pure p (hull k (d.Z u))).trans (pure_over_powered p C _)

theorem pure_lower (u : Axis) : Pure p (d.lower u) (d.A u) :=
  (constants_pure p (hull k (d.Z u))).trans (pure_over_powered p (C+C) _)

theorem algebraic_add (u v : Axis) : d.A (u+v) ≤ d.AB u v := by
  have ht : sc (d.B u) (d.B v) ≤ (d.AB u v).toSubfield :=
    sc_le (rel_closed _ _) (fun _ h => d.A_AB _ _ (d.B_A _ h))
      (fun _ h => d.A_AB' _ _ (d.B_A _ h))
  have hh := (constants_mono ((d.sum_delay u v).trans ht)).trans_eq
    (abs_closed k (d.Z u ∪ d.Z v))
  exact fun _ h => hh ((d.pure_shifted _).constants_le h)

end AxisSystem

end Pythagorean.Faces

