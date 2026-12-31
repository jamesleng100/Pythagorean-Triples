import Pythagorean.ProductDilation

/-!
# Transferring the simultaneous dilation to one axis

Scaling by n on all d axes at once gives the same algebraic closure
as scaling by n^d on the chosen axis.
-/

noncomputable section

namespace Pythagorean.Faces.Layer

open Set Function Filter

variable {E : Type} [Field E] {B : Subfield E} {S T : Set E}

theorem acl_eq (h : S ⊆ acl B T) (h' : T ⊆ acl B S) : acl B S = acl B T :=
  Subset.antisymm (acl_trans h) (acl_trans h')

namespace ArrayLaw

variable {M I X K : Type} [DecidableEq I] [Field K] {P : Ultrafilter M}
    {Q : M → Ultrafilter X} {F : Fields Q K} {r : ℕ} [∀ m, IsAlgClosed (F m)]
    {Z : ∀ m, Position I → Set (Values (Q m) K)}
    {v : M → Position I} {n l : M → ℕ}

theorem accumulate (h : ArrayLaw P F r Z) (hv : ∀ m, Live (v m)) (hn : ∀ m, 0 < n m)
    (i : I) (s : Finset I) :
    acl (field P F) (entries P Z (dilateSet s v n)) =
      acl (field P F) (entries P Z (dilateAt v i (fun m => n m ^ s.card))) := by
  induction s using Finset.induction_on generalizing v with
  | empty =>
    have he : dilateSet ∅ v n = dilateAt v i (fun m => n m ^ (∅ : Finset I).card) := by
      funext m j
      simp [dilateSet,dilate_apply]
    rw [he]
  | @insert j s hj ih =>
    rw [dilate_insert hj,Finset.card_insert_of_notMem hj]
    have hs := dilateSet_live hv hn s
    rw [acl_eq (h.move hs hn j i) (h.move hs hn i j),dilate_comm,
      ih (dilate_live hv hn i),dilate_power]

def allAxes (v : M → Position I) (n : M → ℕ) := fun m i => n m • v m i

theorem simultaneous [Fintype I] (h : ArrayLaw P F r Z)
    (hv : ∀ m, Live (v m)) (hn : ∀ m, 0 < n m) (i : I) :
    acl (field P F) (entries P Z (allAxes v n)) =
      acl (field P F) (entries P Z (dilateAt v i (fun m => n m ^ Fintype.card I))) := by
  have he : dilateSet Finset.univ v n = allAxes v n := by
    funext m j
    simp [dilateSet,allAxes]
  simpa only [he,Finset.card_univ] using h.accumulate hv hn i Finset.univ

theorem difference [Fintype I] (h : ArrayLaw P F r Z)
    (hv : ∀ m, Live (v m)) (hn : ∀ m, 0 < n m) (hl : ∀ m, 0 < l m)
    (hle : ∀ m, l m ≤ n m)
    (hd : entries P Z (allAxes v l) ⊆ acl (field P F) (entries P Z (allAxes v n)))
    (i : I) :
    entries P Z (dilateAt v i (fun m => n m ^ Fintype.card I - l m ^ Fintype.card I)) ⊆
      acl (field P F) (entries P Z (dilateAt v i (fun m => n m ^ Fintype.card I))) := by
  let a := fun m => n m ^ Fintype.card I • v m i
  let b := fun m => l m ^ Fintype.card I • v m i
  have hb : entries P Z (changeAt v i b) ⊆ acl (field P F) (entries P Z (changeAt v i a)) := by
    have he := acl_trans hd
    rw [h.simultaneous hv hl i,h.simultaneous hv hn i] at he
    exact subset_acl.trans he
  have hs : (fun m => (n m ^ Fintype.card I - l m ^ Fintype.card I) • v m i) = a-b := by
    funext m
    change _ = n m ^ Fintype.card I • v m i - l m ^ Fintype.card I • v m i
    apply eq_sub_iff_add_eq.mpr
    rw [← add_smul,Nat.sub_add_cancel (Nat.pow_le_pow_left (hle m) _)]
  unfold dilateAt
  rw [hs]
  exact (h.sub v i a b).trans (acl_trans (union_subset subset_acl hb))

end ArrayLaw

end Pythagorean.Faces.Layer

