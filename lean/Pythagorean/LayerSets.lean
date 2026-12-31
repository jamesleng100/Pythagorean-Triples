import Pythagorean.LayerProjection

/-!
# Sets of entries across a sequence of samples
-/

noncomputable section

namespace Pythagorean.Faces.Layer

open Set Filter

variable {M X K J : Type} [Field K] {P : Ultrafilter M} {Q : M → Ultrafilter X}
  {F A H : Fields Q K} {S T Y : ∀ m, Set (Values (Q m) K)}

def gather (P : Ultrafilter M) (S : ∀ m, Set (Values (Q m) K)) : Set (Whole P Q K) :=
  {x | ∀ᶠ m in (P : Filter M), cut x m ∈ S m}

theorem mem_gather {x : Whole P Q K} :
    x ∈ gather P S ↔ ∀ᶠ m in (P : Filter M), cut x m ∈ S m := Iff.rfl

theorem gather_mono (h : ∀ᶠ m in (P : Filter M), S m ⊆ T m) :
    gather P S ⊆ gather P T :=
  fun _ hx => mem_gather.mpr ((h.and (mem_gather.mp hx)).mono fun _ hh => hh.1 hh.2)

theorem gather_field (h : ∀ m, S m ⊆ A m) : gather P S ⊆ field P A :=
  fun _ hx => mem_field.mpr ((mem_gather.mp hx).mono fun m hm => h m hm)

theorem gather_empty (h : ∀ m, S m = ∅) : gather P S = ∅ := by
  ext x
  refine iff_of_false (fun hx => ?_) (by simp)
  obtain ⟨m,hm⟩ := (mem_gather.mp hx).exists
  rw [h m] at hm
  exact hm

theorem gather_union (P : Ultrafilter M) (S T : ∀ m, Set (Values (Q m) K)) :
    gather P (fun m => S m ∪ T m) = gather P S ∪ gather P T := by
  ext x
  change {m | cut x m ∈ S m} ∪ {m | cut x m ∈ T m} ∈ P ↔
    {m | cut x m ∈ S m} ∈ P ∨ {m | cut x m ∈ T m} ∈ P
  exact Ultrafilter.union_mem_iff

theorem gather_range [Finite J] (P : Ultrafilter M) (z : ∀ m, J → Values (Q m) K) :
    gather P (fun m => range (z m)) = range (fun i => pack P (fun m => z m i)) := by
  ext x
  constructor
  · intro hx
    have h : ∀ᶠ m in (P : Filter M), ∃ i, z m i = cut x m := hx
    obtain ⟨i,hi⟩ := Ultrafilter.eventually_exists_iff.mp h
    exact ⟨i,eq_iff.mpr (((cut_pack P _).and hi).mono fun _ hh => hh.1.trans hh.2)⟩
  rintro ⟨i,rfl⟩
  exact mem_gather.mpr ((cut_pack P _).mono fun m h => ⟨i,h.symm⟩)

theorem gather_projects (hd : ∀ m, Projects (A m) (H m) (F m)) (hf : ∀ m, F m ≤ A m)
    (hs : ∀ m, S m ⊆ A m) (ht : ∀ m, T m ⊆ A m) (hy : ∀ m, Y m ⊆ H m)
    (h : gather P T ⊆ acl (field P F) (gather P S ∪ gather P Y)) :
    gather P T ⊆ acl (field P F) (gather P S) :=
  fun _ hx => (lift_projects P hd).algebraic (field_mono (Eventually.of_forall hf))
    (gather_field hs) (gather_field hy) (gather_field ht hx) (h hx)

end Pythagorean.Faces.Layer

