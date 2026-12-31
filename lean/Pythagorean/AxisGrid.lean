import Pythagorean.DirectionGrid

/-!
# Restriction to one line in the product grid
-/

noncomputable section

namespace Pythagorean.Faces

open Set Function

variable {I J E R : Type} [DecidableEq I] [Field E] {F : Subfield E}

theorem BasisDirections.update {t : DirectionsAt I} (ht : BasisDirections t)
    (i : I) (s : Fin 3 → Axis) (hs : Lin3 (s 0) (s 1) (s 2)) :
    BasisDirections (Function.update t i s) := by
  intro j
  by_cases hj : j = i
  · subst j
    simpa using hs
  simpa only [Function.update_of_ne hj] using ht j

theorem atGrid_update (t : DirectionsAt I) (z : I → Fin 3)
    (i : I) (s : Fin 3 → Axis) (l : Fin 3) :
    atGrid (update t i s) (update z i l) = update (atGrid t z) i (s l) := by
  funext j
  by_cases hj : j = i
  · subst j
    simp [atGrid]
  simp only [atGrid,update_of_ne hj]

namespace GridFree

variable [Fintype J] {W : Position I → J → E} (h : GridFree F W)
  {i : I} {v : Position I}

include h

theorem line_rank [Fintype R] (hv : Away v i) (s : Fin 3 → Axis)
    (hs : Lin3 (s 0) (s 1) (s 2)) {c : R → Fin 3} (hc : Injective c) {S : Set E}
    (he : ∀ z, slice (block W) v i (s (c z)) ⊆ S) :
    (↑(Fintype.card R * Fintype.card J) : ℕ∞) ≤ (geom F).eRk S := by
  obtain ⟨t,ht,ht'⟩ := complete_position
    (valid_update.mpr (show Away v i ∧ s 0 ≠ 0 from ⟨hv,hs.first_two.left⟩))
  have hz : atGrid t 0 = update v i (s 0) := funext ht'
  apply h.minor_rank (ht.update i s hs) (c := fun z => update (0 : I → Fin 3) i (c z))
  · intro z z' he'
    apply hc
    simpa using congrFun he' i
  intro z
  rw [atGrid_update,hz,update_idem]
  exact he z

theorem line (hv : Away v i) (hadd : ∀ a b,
    slice (block W) v i (a+b) ⊆ acl F (slice (block W) v i a ∪ slice (block W) v i b)) :
    UnsignedLine F (Fintype.card J) (slice (block W) v i) where
  zero := block_zero W _ (fun hu => (valid_update.mp hu).2 rfl)
  size := by
    intro a
    unfold slice
    by_cases he : a = 0
    · simp [block_zero W _ (show ¬ Live (update v i a) from
        fun hu => (valid_update.mp hu).2 he)]
    have hl := valid_update.mpr (And.intro hv he)
    rw [block_live hl,← (h.one hl).indep.eRk_eq_encard,(h.one hl).rank]
  rank := by
    intro a ha
    have hl := valid_update.mpr (And.intro hv ha)
    rw [slice,block_live hl,(h.one hl).rank]
  pair := by
    intro a b hab
    obtain ⟨c,hc⟩ := hab.generic_triple.exists
    have hj := h.line_rank (S := slice (block W) v i a ∪ slice (block W) v i b)
      hv ![a,b,c] hc (c := fun z : Fin 2 => z.castSucc) (by
        intro x y he
        exact Fin.ext (congrArg (fun u : Fin 3 => u.val) he)) (by
        intro z
        rcases (show z = 0 ∨ z = 1 by omega) with rfl|rfl
        · exact subset_union_left
        exact subset_union_right)
    simpa only [Fintype.card_fin,two_mul,Nat.cast_add] using hj
  triple := by
    intro a b c hc
    have hj := h.line_rank (S := slice (block W) v i a ∪ slice (block W) v i b ∪
      slice (block W) v i c) hv ![a,b,c] hc (c := id) injective_id (by
        intro z
        rcases (show z = 0 ∨ z = 1 ∨ z = 2 by omega) with rfl|rfl|rfl
        · exact subset_union_left.trans subset_union_left
        · exact subset_union_right.trans subset_union_left
        exact subset_union_right)
    simpa only [Fintype.card_fin,show ∀ n : ℕ, 3*n = n+n+n by intro n; omega,
      Nat.cast_add] using hj
  add := hadd

end GridFree

end Pythagorean.Faces

