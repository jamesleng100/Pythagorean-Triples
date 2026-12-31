import Pythagorean.LayerRanks
import Pythagorean.UnsignedLine

/-!
# Sign recovery with changing directions

The auxiliary pair is chosen on each layer. The rank inequalities
pass to the stack, where the two rank reversals are performed.
-/

noncomputable section

namespace Pythagorean.Faces.Layer

open Set Filter

variable {M X K : Type} [Field K] {P : Ultrafilter M} {Q : M → Ultrafilter X}
    {F : Fields Q K} {S T : ∀ m, Set (Values (Q m) K)}
    {Z : ∀ m, Axis → Set (Values (Q m) K)} {r : ℕ}

theorem gather_congr (h : ∀ᶠ m in (P : Filter M), S m = T m) : gather P S = gather P T :=
  Subset.antisymm (gather_mono (h.mono fun _ he => he.subset))
    (gather_mono (h.mono fun _ he => he.symm.subset))

def line (P : Ultrafilter M) (Z : ∀ m, Axis → Set (Values (Q m) K)) (a : M → Axis) :=
  gather P (fun m => Z m (a m))

theorem line_sign (hl : ∀ᶠ m in (P : Filter M), UnsignedLine (F m) r (Z m))
    (hd : ∀ a b, line P Z (a+b) ⊆ acl (field P F) (line P Z a ∪ line P Z b))
    (a : M → Axis) : line P Z (-a) ⊆ acl (field P F) (line P Z a) := by
  by_cases h : ∀ᶠ m in (P : Filter M), a m = 0
  · have he : line P Z (-a) = line P Z a := gather_congr (h.mono fun m hh => by simp [hh])
    rw [he]
    exact subset_acl
  have hn : ∀ᶠ m in (P : Filter M), a m ≠ 0 := Ultrafilter.compl_mem_iff_notMem.mpr h
  have choose_axes (m : M) (hm : a m ≠ 0) : ∃ b c, Lin3 (a m) b c := by
    obtain ⟨b,hb⟩ := (generic_pair hm).exists
    exact ⟨b,hb.generic_triple.exists⟩
  choose! b c hbc using choose_axes
  have hs (u) : (line P Z u).encard ≤ r :=
    gather_size (hl.mono fun m hh => hh.size (u m))
  have ht := hn.and hl
  have pair (u : M → Axis) (hu : ∀ m, a m ≠ 0 → Lin2 (a m) (u m)) :
      (r:ℕ∞) + r ≤ (geom (field P F)).eRk (line P Z u ∪ line P Z (a+u)) := by
    rw [← Nat.cast_add]
    unfold line
    rw [← gather_union]
    exact gather_rank (ht.mono fun m hh => by
      rw [Nat.cast_add]
      exact hh.2.pair (hu m hh.1).add_left.symm)
  refine sign_from_three hs hd (gather_rank (ht.mono fun _ hh => hh.2.rank hh.1))
    (pair b fun m h => (hbc m h).first_two) (pair c fun m h => (hbc m h).first_last) ?_
  unfold line
  rw [← Nat.cast_add,← Nat.cast_add,← gather_union,← gather_union]
  exact gather_rank (ht.mono fun m hh => by
    rw [Nat.cast_add,Nat.cast_add]
    exact hh.2.triple (hbc m hh.1))

theorem line_sub (hl : ∀ᶠ m in (P : Filter M), UnsignedLine (F m) r (Z m))
    (hd : ∀ a b, line P Z (a+b) ⊆ acl (field P F) (line P Z a ∪ line P Z b))
    (a b : M → Axis) :
    line P Z (a-b) ⊆ acl (field P F) (line P Z a ∪ line P Z b) := by
  rw [sub_eq_add_neg]
  exact (hd _ _).trans (acl_trans (union_subset (subset_union_left.trans subset_acl)
    ((line_sign hl hd b).trans (acl_mono subset_union_right))))

end Pythagorean.Faces.Layer

