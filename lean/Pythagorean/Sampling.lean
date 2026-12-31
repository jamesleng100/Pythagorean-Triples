import Pythagorean.GridArrangement
import Pythagorean.ShiftAddition
import Pythagorean.IndependentClosures

/-!
# A single sample and the array that it induces
-/

noncomputable section

namespace Pythagorean.Faces

open Set Filter Function

theorem FreeValues.constants_base {I E : Type} [Field E] {B : Subfield E}
    {x : I → E} (h : FreeValues B x) : FreeValues (constants B) x := by
  intro i hi
  apply h i
  refine acl_of_algebraic_entries (mem_acl.mp hi) ?_
  have he : hull (constants B) (x '' {i}ᶜ) ≤ aclField B (x '' {i}ᶜ) :=
    hull_le (fun _ hv => mem_aclField.mpr (in_acl_of_algebraic (mem_constants.mp hv)))
      (fun _ hv => mem_aclField.mpr (subset_acl hv))
  exact fun _ ht => mem_aclField.mp (he ht)

abbrev GridIndex (d : ℕ) := Position (Fin d)
abbrev Shifts (d : ℕ) (X : Type) := GridIndex d → Shift d X

variable {d s r : ℕ} {X K : Type} [Field K] {η : D →* Kˣ}
    {w : Presentation (Variables d) K η} {Q : Ultrafilter X}
    {R : Changes d X} {b : X → Backdrop d s r} {A : Shifts d X}
    {E : Set (Probe d s)}

def sectionField (Q : Ultrafilter X) (R : Changes d X) (K : Type) [Field K] : Subfield (Values Q K) :=
  constants (E := Values Q K) (Generated Q (Missing R K))

def gridRows (b : X → Backdrop d s r) (A : Shifts d X)
    (t : DirectionsAt (Fin d)) (j : Fin r) (z : Fin d → Fin 3) :=
  shifted b (A (atGrid t z)) j

structure Sampling (w : Presentation (Variables d) K η) (E : Set (Probe d s))
    (Q : Ultrafilter X) (R : Changes d X) (b : X → Backdrop d s r) (A : Shifts d X) : Prop where
  clean : Clean R b
  split : ∀ v, SplitShift R (A v)
  ready : ∀ v, Live v → RecoverRows w Q R b (A v)
  grid : ∀ t, BasisDirections t → ∀ j z,
    CanFreeze Q (gridRows b A t j z)
      (Missing R K ∪ otherEntries w (gridRows b A t j) z)
      (range (inputs w (gridRows b A t j z)))
  test : ∀ v u i j, ∀ᶠ x in (Q : Filter X), testPoint b (A v) (A u) i j x ∈ E
  off : ∀ (v : GridIndex d) i a t x k, k ≠ i →
    A (update v i a) x k = A (update v i t) x k
  add : ∀ (v : GridIndex d) i a t x,
    A (update v i (a+t)) x = update (A (update v i a) x) i
      (A (update v i a) x i + A (update v i t) x i)

namespace Sampling

variable (h : Sampling w E Q R b A)
include h

theorem independent (hw : Least w) (j : Fin r) :
    GridFree (sectionField Q R K) (fun v => topValues w Q b (A v)) := by
  intro t ht
  have hi := hw.free_grid (h.grid t ht j)
    (fun z => (h.ready _ (ht.live z)).inside j)
    (fun z _ _ hf => Missing.sides hf (clean_row h.clean (h.split _) j))
  have he : sampleMap Q ∘ gridEntries w (gridRows b A t j) =
      fun p : (Fin d → Fin 3) × w.topList => topValues w Q b (A (atGrid t p.1)) p.2 := by
    funext p
    exact congrArg (sampleMap Q) (inputs_shifted p.2 j)
  rw [he] at hi
  exact hi.constants_base

theorem inner [Fintype w.topList] (hw : Least w) (he : ProbeFamily w E)
    (hr : r = w.topList.ncard) (j : Fin r) :
    Arrangement (sectionField Q R K) (Fintype.card w.topList)
      (block (fun v => topValues w Q b (A v))) := by
  apply (h.independent hw j).arrangement
  intro v i a t
  by_cases ha : a = 0
  · rw [ha,zero_add]
    exact subset_union_right.trans subset_acl
  by_cases ht : t = 0
  · rw [ht,add_zero]
    exact subset_union_left.trans subset_acl
  by_cases hc : Live (update v i (a+t))
  · have hv := (valid_update.mp hc).1
    unfold slice
    rw [block_live hc,block_live (valid_update.mpr ⟨hv,ha⟩),block_live (valid_update.mpr ⟨hv,ht⟩)]
    exact (h.ready _ hc).axis_add he hw hr (h.split _) (h.split _) (h.off v i a t)
      (h.add v i a t) (h.test _ _ i) (h.test _ _ i) le_constants
  unfold slice
  rw [block_zero _ _ hc]
  exact empty_subset _

end Sampling

end Pythagorean.Faces

