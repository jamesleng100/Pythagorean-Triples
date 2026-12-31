import Pythagorean.UnsignedLine
import Pythagorean.SlopeObstruction

/-!
# Applying the obstruction to unsigned arrays
-/

noncomputable section

namespace Pythagorean.Faces.UnsignedLine

open Set

variable {E : Type} [Field E] {F : Subfield E} {Z : Axis → Set E} {r p C : ℕ}
    (h : UnsignedLine F r Z)

theorem sym_bound (h : UnsignedLine F r Z) (a : Axis) :
    (geom F).eRk (signedLine Z a) ≤ r :=
  (rank_le_of_acl (h.sym_span a)).trans (((geom F).eRk_le_encard _).trans (h.size _))

def axis (h : UnsignedLine F r Z)
    (hd : ∀ a b, Delay p C (hull F (Z a ∪ Z b)) (Z (a+b))) : AxisSystem F p C where
  Z := signedLine Z
  zero := by simp [signedLine,h.zero]
  neg a := by rw [signedLine,signedLine,neg_neg,union_comm]
  finite a := (finite_of_encard_le_coe (h.size _)).union (finite_of_encard_le_coe (h.size _))
  add a b := by
    unfold signedLine
    rw [neg_add]
    exact ((hd a b).mono (hull_mono le_rfl
      (union_subset_union subset_union_left subset_union_left))).union
      ((hd (-a) (-b)).mono (hull_mono le_rfl
        (union_subset_union subset_union_right subset_union_right)))
  pair_rank := by
    intro a b hi
    exact (add_le_add (h.sym_bound a) (h.sym_bound b)).trans ((h.pair hi).trans
      ((geom F).eRk_mono (union_subset_union subset_union_left subset_union_left)))
  triple_rank := by
    intro a b c hi
    have ht := ((geom F).eRk_union_le_eRk_add_eRk (signedLine Z a) (signedLine Z b)).trans
      (add_le_add (h.sym_bound a) (h.sym_bound b))
    exact (add_le_add ht (h.sym_bound c)).trans ((h.triple hi).trans
      ((geom F).eRk_mono (union_subset_union
        (union_subset_union subset_union_left subset_union_left) subset_union_left)))

theorem obstruction [IsAlgClosed E] [IsAlgClosed F] [Fact p.Prime] [CharP E p]
    (h : UnsignedLine F r Z) (hr : 0 < r)
    (hd : ∀ a b, Delay p C (hull F (Z a ∪ Z b)) (Z (a+b)))
    {u : Axis} {n m M j : ℕ} (hu : u ≠ 0) (hn : 0 < n) (hp : ¬ p ∣ n)
    (hm : 0 < m) (hM : p^M ∣ m) (hj : C+C+j < M)
    (he : Delay p j (hull F (Z (m • u))) (signedLine Z (n • u))) : False := by
  have ht : n • u ≠ 0 := ((generic_pair hu).exists.choose_spec.mul_left hn).left
  have hs : 0 < (geom F).eRk (signedLine Z u) := by rw [h.sym_rank hu]; exact_mod_cast hr
  exact (h.axis hd).frobenius_obstruction hu hn hp hm hM
    ((h.sym_rank hu).le.trans (h.sym_rank ht).ge) hs hj
      (he.mono (hull_mono le_rfl subset_union_left))

end Pythagorean.Faces.UnsignedLine

