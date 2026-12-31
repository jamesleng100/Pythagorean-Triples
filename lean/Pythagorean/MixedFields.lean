import Pythagorean.FractionSupport
import Pythagorean.MinpolyCoefficients

/-!
# Intersection of mixed fields

A shortest representation over the smaller right field still has its
rigidity property with the right field enlarged. This gives the intersection
directly, without choosing separating transcendence bases.
-/

noncomputable section

namespace Pythagorean.Faces

open Set

variable {E : Type} [Field E] {P Q L M : Subfield E} {S T : Set E} {x : E}

theorem hull_mono (hp : P ≤ Q) (hs : S ⊆ T) : hull P S ≤ hull Q T :=
  hull_le (hp.trans base_le_hull) (hs.trans subset_hull)

theorem hull_comm (P Q : Subfield E) : hull P (Q : Set E) = hull Q (P : Set E) :=
  le_antisymm (hull_le (fun _ h => subset_hull h) fun _ h => base_le_hull h)
    (hull_le (fun _ h => subset_hull h) fun _ h => base_le_hull h)

theorem hull_comp (P : Subfield E) (S T : Set E) :
    hull (hull P S) T = hull P (S ∪ T) := by
  refine le_antisymm (hull_le (hull_mono le_rfl subset_union_left)
    (subset_union_right.trans subset_hull)) ?_
  exact hull_le (base_le_hull.trans base_le_hull)
    (union_subset (fun _ h => base_le_hull (subset_hull h)) subset_hull)

def Short.weaken (R : Short L Q x) (h : Q ≤ M) : Short L M x :=
  ⟨R.J,R.s,R.u,R.v,R.c,fun i => h (R.hu i),fun i => h (R.hv i),R.fraction,R.shortest⟩

variable {k : Type} [Field k] [Algebra k E] {A H : IntermediateField k E}

theorem mixed_hull (hd : A.LinearDisjoint H) (hk : ∀ a : k, algebraMap k E a ∈ P)
    (hp : P ≤ A.toSubfield) (hq : Q ≤ H.toSubfield)
    (hl : x ∈ hull P (H : Set E)) (hr : x ∈ hull A.toSubfield (Q : Set E)) :
    x ∈ hull P (Q : Set E) := by
  obtain ⟨R⟩ := shortest_fraction hr
  have hh : R.s.Nonempty := by
    by_contra h
    exact R.fraction.2.1 (by simp [lin,Finset.not_nonempty_iff_eq_empty.mp h])
  obtain ⟨j,hj⟩ := hh
  apply R.recover hj
  intro i hi
  exact (R.weaken hq).ratio_in hd A.algebraMap_mem le_rfl
    (hull_mono le_rfl (fun _ h => hq h) hr) hk hp hl hj hi

theorem mixed_sep {p : ℕ} [Fact p.Prime] [CharP E p]
    (hd : A.LinearDisjoint H) (hk : ∀ a : k, algebraMap k E a ∈ P)
    (hp : P ≤ A.toSubfield) (hq : Q ≤ H.toSubfield)
    (ha : Pure p P A) (hh : Pure p Q H)
    (hl : x ∈ sep (hull P (H : Set E))) (hr : x ∈ sep (hull A.toSubfield (Q : Set E))) :
    x ∈ sep (hull P (Q : Set E)) := by
  let B := hull A.toSubfield (H : Set E)
  have h₁ : hull P (H : Set E) ≤ B := hull_mono hp Subset.rfl
  have h₂ : hull A.toSubfield (Q : Set E) ≤ B := hull_mono le_rfl fun _ h => hq h
  have h₃ : hull P (Q : Set E) ≤ B := hull_mono hp fun _ h => hq h
  have hb : x ∈ sep B := sep_mono h₁ hl
  have hp₁ : Pure p (hull P (H : Set E)) B :=
    pure_hull (ha.mono base_le_hull) (pure_inside subset_hull)
  have hp₂ : Pure p (hull A.toSubfield (Q : Set E)) B :=
    pure_hull (pure_inside fun _ h => base_le_hull h) (hh.mono (fun _ h => subset_hull h))
  apply sep_of_minCoeffs h₃ hb
  intro y hy
  exact mixed_hull hd hk hp hq ((sep_iff_minCoeffs h₁ hp₁ hb).mp hl hy)
    ((sep_iff_minCoeffs h₂ hp₂ hb).mp hr hy)

end Pythagorean.Faces

