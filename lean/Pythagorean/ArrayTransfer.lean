import Pythagorean.ArrayPlane
import Pythagorean.LayerLine
import Pythagorean.PlaneStack

/-!
# Moving one multiplier in a product array
-/

noncomputable section

namespace Pythagorean.Faces.Layer

open Set Function Filter

variable {M I X K : Type} [DecidableEq I] [Field K] {P : Ultrafilter M}
    {Q : M → Ultrafilter X} {F : Fields Q K} {r : ℕ}

def entries (P : Ultrafilter M) (Z : ∀ m, Position I → Set (Values (Q m) K))
    (v : M → Position I) := gather P (fun m => Z m (v m))

def changeAt (v : M → Position I) (i : I) (a : M → Axis) :=
  fun m => update (v m) i (a m)

def dilateAt (v : M → Position I) (i : I) (n : M → ℕ) :=
  changeAt v i (fun m => n m • v m i)

structure ArrayLaw (P : Ultrafilter M) (F : Fields Q K) (r : ℕ)
    (Z : ∀ m, Position I → Set (Values (Q m) K)) : Prop where
  inner : ∀ m, Arrangement (F m) r (Z m)
  add : ∀ v i a b, entries P Z (changeAt v i (a+b)) ⊆
    acl (field P F) (entries P Z (changeAt v i a) ∪ entries P Z (changeAt v i b))

namespace ArrayLaw

variable {Z : ∀ m, Position I → Set (Values (Q m) K)}
  {i j : I} {v : M → Position I} {n : M → ℕ}

theorem sub (h : ArrayLaw P F r Z) (v : M → Position I) (i : I) (a b : M → Axis) :
    entries P Z (changeAt v i (a-b)) ⊆
    acl (field P F) (entries P Z (changeAt v i a) ∪ entries P Z (changeAt v i b)) := by
  by_cases he : ∀ᶠ m in (P : Filter M), Away (v m) i
  · exact line_sub (Z := fun m => slice (Z m) (v m) i)
      (he.mono fun m hm => (h.inner m).axis _ _ hm) (h.add v i) a b
  have hn : ∀ᶠ m in (P : Filter M), ¬ Away (v m) i := Ultrafilter.compl_mem_iff_notMem.mpr he
  intro x hx
  obtain ⟨m,hm,ht⟩ := (hn.and (mem_gather.mp hx)).exists
  have ht' : cut x m ∈ slice (Z m) (v m) i ((a-b) m) := ht
  rw [unsigned_off (h.inner m).zero hm] at ht'
  exact ht'.elim

def two (h : ArrayLaw P F r Z) (he : i ≠ j) (v : M → Position I) : Plane P F where
  D m := (h.inner m).pairs he (v m)
  left := by
    intro a u b
    change entries P Z (changeAt (changeAt v i (a-u)) j b) ⊆ acl (field P F)
      (entries P Z (changeAt (changeAt v i a) j b) ∪ entries P Z (changeAt (changeAt v i u) j b))
    have ht (w : M → Axis) :
        changeAt (changeAt v i w) j b = changeAt (changeAt v j b) i w :=
      funext fun _ => update_twice he
    rw [ht,ht,ht]
    exact h.sub _ _ _ _
  right := fun a b u => h.sub (changeAt v i a) j b u

variable [∀ m, IsAlgClosed (F m)]

theorem move (h : ArrayLaw P F r Z) (hv : ∀ m, Live (v m)) (hn : ∀ m, 0 < n m)
    (i j : I) :
    entries P Z (dilateAt v i n) ⊆ acl (field P F) (entries P Z (dilateAt v j n)) := by
  by_cases he : i = j
  · subst j
    exact subset_acl
  have ht := (h.two he v).transfer (a := fun m => v m i) (b := fun m => v m j)
    (fun m => (h.inner m).full he (hv m)) (fun m => hv m i) (fun m => hv m j) hn
  have h₁ :
      (h.two he v).points (Plane.mult n (fun m => v m i)) (fun m => v m j) =
        entries P Z (dilateAt v i n) := by
    apply gather_congr
    apply Eventually.of_forall
    intro m
    change Z m (update (update (v m) i (n m • v m i)) j (v m j)) = _
    rw [update_comm he,update_eq_self]
    rfl
  have h₂ :
      (h.two he v).points (fun m => v m i) (Plane.mult n (fun m => v m j)) =
        entries P Z (dilateAt v j n) := by
    apply gather_congr
    apply Eventually.of_forall
    intro m
    change Z m (update (update (v m) i (v m i)) j (n m • v m j)) = _
    rw [update_eq_self]
    rfl
  rwa [h₁,h₂] at ht

end ArrayLaw

end Pythagorean.Faces.Layer

