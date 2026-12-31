import Pythagorean.FlagSpan

/-!
# Rank of the four auxiliary pairs relative to the initial pair
-/

noncomputable section

namespace Pythagorean.Faces

open Set

variable {K : Type} [Field K] {F : Subfield K} {r s : ℕ}

theorem rank_increment {A Y S : Set K} (hs : (geom F).eRk S ≤ s)
    (h : (r : ℕ∞) + s ≤ (geom F).eRk (A ∪ S)) (hy : Y ⊆ acl F S) :
    (geom F).eRk Y + r ≤ (geom F).eRk (A ∪ Y) := by
  let M := geom F
  have ht : Y ⊆ (A ∪ Y) ∩ acl F S := subset_inter subset_union_right hy
  have hu : A ∪ S ⊆ (A ∪ Y) ∪ acl F S := union_subset_union subset_union_left subset_acl
  have he : M.eRk (acl F S) ≤ s := (M.eRk_closure_eq S).le.trans hs
  apply (ENat.add_le_add_iff_right (k := (s:ℕ∞)) (by simp)).mp
  rw [add_assoc]
  exact (add_le_add (M.eRk_mono ht) (h.trans (M.eRk_mono hu))).trans
    ((M.eRk_inter_add_eRk_union_le _ _).trans (add_le_add le_rfl he))

namespace Pairs

variable {A B : Type} [AddCommGroup A] [AddCommGroup B] (P : Pairs A B F)

theorem marked_bound (hr : ∀ a b, (geom F).eRk (P.Z a b) ≤ r)
    (a u c : A) (b v w : B) : (geom F).eRk (P.marked a u c b v w) ≤ ↑(8*r) := by
  have h {S : Set K} (m : ℕ) (a : A) (b : B)
      (hs : (geom F).eRk S ≤ ↑(m*r)) :
      (geom F).eRk (S ∪ P.Z a b) ≤ ↑((m+1)*r) := by
    rw [Nat.succ_mul,Nat.cast_add]
    exact ((geom F).eRk_union_le_eRk_add_eRk _ _).trans (add_le_add hs (hr a b))
  unfold marked
  apply h 7
  apply h 6
  apply h 5
  apply h 4
  apply h 3
  apply h 2
  apply h 1
  simpa using hr a v

theorem auxiliary_independent (hr : ∀ a b, (geom F).eRk (P.Z a b) ≤ r)
    (a s c : A) (b t w : B) (n : ℕ) (hn : 0 < n)
    (hg : ↑(9*r) ≤ (geom F).eRk
      (P.grid a (s-n • a) c ((n*(n+1)) • b) (n • b-t) w)) :
    (geom F).eRk (P.auxiliary a s b t n) + r ≤
      (geom F).eRk (P.Z a b ∪ P.auxiliary a s b t n) := by
  have hl := rank_le_of_acl
    (P.grid_over_marked a (s-n • a) c ((n*(n+1)) • b) (n • b-t) w)
  have hu : P.Z a ((n*(n+1)) • b) ⊆ acl F (P.Z a b) :=
    (P.known (P.Z a b)).multipleR (show (P.known (P.Z a b)).holds a b from subset_acl) _
  have ht := P.four_over_marked a s c b t w n hn
  refine rank_increment (P.marked_bound hr _ _ _ _ _ _) ?_ ht
  rw [← Nat.cast_add,show r+8*r = 9*r by omega]
  exact hg.trans (hl.trans (rank_le_of_acl
    (union_subset (hu.trans (acl_mono subset_union_left)) (subset_union_right.trans subset_acl))))

end Pairs

end Pythagorean.Faces

