import Pythagorean.LayerFields
import Pythagorean.RankReversal
import Pythagorean.DegreeFrobenius

/-!
# Descent of a witness from the stacked field

Each coefficient belonging to the layer field can be represented by
one function with good sections at every index. This keeps the proof
valid even when the original expressions for the coefficients have
unbounded complexity on individual layers.
-/

noncomputable section

namespace Pythagorean.Faces.Layer

open Set Filter

variable {M X K J : Type} [Field K] {P : Ultrafilter M} {Q : M → Ultrafilter X}
    {F : Fields Q K} {x : Whole P Q K}

def admissible (F : Fields Q K) := {f : M × X → K | ∀ m, rows Q f m ∈ F m}

theorem represent_field (P : Ultrafilter M) (F : Fields Q K) :
    field P F = Generated (stack P Q) (admissible F) := by
  classical
  refine le_antisymm ?_ (base_stack fun _ h => Eventually.of_forall h)
  intro z hz
  let f := fun u : M × X => if cut z u.1 ∈ F u.1 then rep z u else 0
  have he : sampleMap (stack P Q) f = z := by
    refine (read_eq.mpr ?_).trans (read_rep z)
    filter_upwards [mem_field.mp hz] with m hm
    have h : f ∘ Prod.mk m = rep z ∘ Prod.mk m := by
      funext y
      simp [f,hm]
    rw [rows,rows,h]
  rw [← he]
  apply mem_generated
  intro m
  by_cases hm : cut z m ∈ F m
  · have h : f ∘ Prod.mk m = rep z ∘ Prod.mk m := by
      funext y
      simp [f,hm]
    rw [rows,h]
    exact hm
  have h : f ∘ Prod.mk m = 0 := by funext y; simp [f,hm]
  rw [rows,h,map_zero]
  exact (F m).zero_mem

theorem bounded (h : IsAlgebraic (field P F) x) :
    ∃ n, ∀ᶠ m in (P : Filter M), Bounded (F m) (cut x m) n := by
  have he : IsAlgebraic (Generated (stack P Q) (admissible F))
      (sampleMap (stack P Q) (rep x)) := by
    rw [← represent_field,read_rep]
    exact h
  exact bounded_on_stack (S := admissible F) F (fun m _ ht => ht m) he

theorem transfer {S : Set (Whole P Q K)} {T : ∀ m, Set (Values (Q m) K)}
    (hs : ∀ y ∈ S, ∀ᶠ m in (P : Filter M), cut y m ∈ T m)
    (h : x ∈ acl (field P F) S) :
    ∃ n, ∀ᶠ m in (P : Filter M), Bounded (hull (F m) (T m)) (cut x m) n :=
  bounded (algebraic_mono (hull_field hs) (mem_acl.mp h))

theorem free {Y : ∀ m, J → Values (Q m) K} {z : J → Whole P Q K}
    (he : ∀ i, ∀ᶠ m in (P : Filter M), cut (z i) m = Y m i)
    (h : ∀ᶠ m in (P : Filter M), FreeValues (F m) (Y m)) : FreeValues (field P F) z := by
  intro i hi
  have hs : ∀ y ∈ z '' {i}ᶜ, ∀ᶠ m in (P : Filter M), cut y m ∈ Y m '' {i}ᶜ := by
    rintro _ ⟨j,hj,rfl⟩
    exact (he j).mono fun _ hh => ⟨j,hj,hh.symm⟩
  obtain ⟨n,hn⟩ := transfer hs hi
  obtain ⟨m,hf,he',ht⟩ := (h.and ((he i).and hn)).exists
  rw [he'] at ht
  exact hf i (mem_acl.mpr ht.algebraic)

end Pythagorean.Faces.Layer

