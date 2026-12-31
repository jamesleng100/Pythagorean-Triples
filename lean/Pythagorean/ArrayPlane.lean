import Pythagorean.ArrayIndices
import Pythagorean.PlaneProjection

/-!
# Slicing the product array along two axes
-/

noncomputable section

namespace Pythagorean.Faces

open Set Function

variable {I E : Type} [DecidableEq I] [Field E] {F : Subfield E} {r : ℕ}

def nine (W : Axis → Axis → Set E) (a b c u v w : Axis) :=
  W a u ∪ W a v ∪ W a w ∪ W b u ∪ W b v ∪ W b w ∪ W c u ∪ W c v ∪ W c w

structure Arrangement (F : Subfield E) (r : ℕ) (Z : Position I → Set E) : Prop where
  zero : ∀ v, ¬ Live v → Z v = ∅
  axis : ∀ v i, Away v i → UnsignedLine F r (slice Z v i)
  nine_rank : ∀ {i j : I}, i ≠ j → ∀ v, Live v → ∀ {a b c u t w},
    Lin3 a b c → Lin3 u t w → ↑(9*r) ≤ (geom F).eRk (nine (plane Z v i j) a b c u t w)

namespace Arrangement

variable {Z : Position I → Set E} (h : Arrangement F r Z) {v : Position I} {i j : I}

theorem sub (h : Arrangement F r Z) (v : Position I) (i : I) (a b : Axis) :
    slice Z v i (a-b) ⊆ acl F (slice Z v i a ∪ slice Z v i b) := by
  by_cases he : Away v i
  · exact (h.axis _ _ he).sub a b
  rw [unsigned_off h.zero he]
  exact empty_subset _

theorem multiple (h : Arrangement F r Z) (v : Position I) (i : I) (a : Axis)
    {n : ℕ} (hn : 0 < n) : slice Z v i a ⊆ acl F (slice Z v i (n • a)) := by
  by_cases he : Away v i
  · exact (h.axis _ _ he).multiple hn
  rw [unsigned_off h.zero he]
  exact empty_subset _

theorem size (h : Arrangement F r Z) (i : I) (v : Position I) : (Z v).encard ≤ r := by
  by_cases hv : Live v
  · have ht := (h.axis _ _ (hv.away i)).size (v i)
    simpa only [slice,update_eq_self] using ht
  simp [h.zero _ hv]

def pairs (h : Arrangement F r Z) (he : i ≠ j) (v : Position I) : Pairs Axis Axis F where
  Z := plane Z v i j
  zeroL := by
    intro b
    rw [plane_left _ _ he]
    exact h.zero _ (fun hu => (valid_update.mp hu).2 rfl)
  zeroR := fun a => h.zero _ fun hu => (valid_update.mp hu).2 rfl
  subL := by
    intro a u b
    simp only [plane_left _ _ he]
    exact h.sub _ _ _ _
  subR := fun a b t => h.sub (update v i a) j b t
  multR := fun a b _ hn => h.multiple (update v i a) j b hn

theorem full (h : Arrangement F r Z) (he : i ≠ j) (hv : Live v) :
    (h.pairs he v).Full r where
  finite _ _ := finite_of_encard_le_coe (h.size i _)
  bound _ _ := ((geom F).eRk_le_encard _).trans (h.size i _)
  grid_rank := fun ha hb => h.nine_rank he v hv ha hb

end Arrangement

end Pythagorean.Faces

