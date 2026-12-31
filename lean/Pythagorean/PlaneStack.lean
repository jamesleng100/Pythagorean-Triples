import Pythagorean.LayerSets
import Pythagorean.PlaneProjection

/-!
# Transferring a moving dilation from one axis to another

The two endpoint fields need not be algebraic over the original pair
on the stack. They are algebraic on each layer, where the integer
multipliers are fixed. The projection is chosen on each layer, while
the four subtractions are carried out on the whole stack.
-/

noncomputable section

namespace Pythagorean.Faces.Layer

open Set Filter

variable {M X K : Type} [Field K] {P : Ultrafilter M} {Q : M → Ultrafilter X}
    {F : Fields Q K}

structure Plane (P : Ultrafilter M) (F : Fields Q K) where
  D : ∀ m, Pairs Axis Axis (F m)
  left : ∀ a u b : M → Axis,
    gather P (fun m => (D m).Z (a m - u m) (b m)) ⊆
    acl (field P F) (gather P (fun m => (D m).Z (a m) (b m)) ∪
      gather P (fun m => (D m).Z (u m) (b m)))
  right : ∀ a b v : M → Axis,
    gather P (fun m => (D m).Z (a m) (b m - v m)) ⊆
    acl (field P F) (gather P (fun m => (D m).Z (a m) (b m)) ∪
      gather P (fun m => (D m).Z (a m) (v m)))

namespace Plane

variable (d : Plane P F)

def points (a b : M → Axis) := gather P (fun m => (d.D m).Z (a m) (b m))

def movements (S : Set (Whole P Q K)) : Flags (M → Axis) (M → Axis) where
  holds a b := d.points a b ⊆ acl (field P F) S
  zeroL b := (gather_empty (fun m => (d.D m).zeroL (b m))).subset.trans (empty_subset _)
  zeroR a := (gather_empty (fun m => (d.D m).zeroR (a m))).subset.trans (empty_subset _)
  subL := fun h h' => (d.left _ _ _).trans (acl_trans (union_subset h h'))
  subR := fun h h' => (d.right _ _ _).trans (acl_trans (union_subset h h'))

def mult (n : M → ℕ) (a : M → Axis) := fun m => n m • a m

variable {a b : M → Axis} {n : M → ℕ} {r : ℕ}

theorem auxiliary_moves (s t : M → Axis) {S : Set (Whole P Q K)}
    (h : gather P (fun m => (d.D m).auxiliary (a m) (s m) (b m) (t m) (n m)) ⊆ S) :
    (d.movements S).holds (mult n a) b ↔ (d.movements S).holds a (mult n b) := by
  simp only [Pairs.auxiliary,gather_union,union_subset_iff] at h
  obtain ⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩ := h
  let R := d.movements S
  have ha : R.holds (mult n a-s) b := h₁.trans subset_acl
  have hb : R.holds s (b+t) := h₂.trans subset_acl
  have hc : R.holds (a+s) t := h₃.trans subset_acl
  have hd : R.holds a (mult n b-t) := h₄.trans subset_acl
  exact ⟨Flags.transfer_right ha hb hc hd,Flags.transfer_left ha hb hc hd⟩

variable [∀ m, IsAlgClosed (F m)]

theorem both (h : ∀ m, (d.D m).Full r) (ha : ∀ m, a m ≠ 0) (hb : ∀ m, b m ≠ 0)
    (hn : ∀ m, 0 < n m) :
    d.points (mult n a) b ⊆ acl (field P F) (d.points a (mult n b)) ∧
    d.points a (mult n b) ⊆ acl (field P F) (d.points (mult n a) b) := by
  choose s t A H hd hf hl hr hy using
    fun m => (h m).auxiliary_fields (ha m) (hb m) (hn m)
  let Y := gather P (fun m => (d.D m).auxiliary (a m) (s m) (b m) (t m) (n m))
  have he (S : Set (Whole P Q K)) :=
    d.auxiliary_moves (a := a) (b := b) (n := n) s t (S := S ∪ Y) subset_union_right
  constructor
  · refine gather_projects hd hf hr hl hy ?_
    exact (he _).mpr (show d.points a (mult n b) ⊆ _ from subset_union_left.trans subset_acl)
  refine gather_projects hd hf hl hr hy ?_
  exact (he _).mp (show d.points (mult n a) b ⊆ _ from subset_union_left.trans subset_acl)

theorem transfer (h : ∀ m, (d.D m).Full r) (ha : ∀ m, a m ≠ 0) (hb : ∀ m, b m ≠ 0)
    (hn : ∀ m, 0 < n m) :
    d.points (mult n a) b ⊆ acl (field P F) (d.points a (mult n b)) :=
  (d.both h ha hb hn).1

theorem transfer_reverse (h : ∀ m, (d.D m).Full r) (ha : ∀ m, a m ≠ 0) (hb : ∀ m, b m ≠ 0)
    (hn : ∀ m, 0 < n m) :
    d.points a (mult n b) ⊆ acl (field P F) (d.points (mult n a) b) :=
  (d.both h ha hb hn).2

end Plane

end Pythagorean.Faces.Layer

