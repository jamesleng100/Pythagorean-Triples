import Pythagorean.StackRows
import Pythagorean.ArrayTransfer

/-!
# Addition for moving indices on the stack
-/

noncomputable section

namespace Pythagorean.Faces.Layer

open Set Function Filter

variable {d s r : ℕ} {M X K : Type} [Field K] {η : D →* Kˣ}
    {w : Presentation (Variables d) K η} {P : Ultrafilter M} {Q : M → Ultrafilter X}
    {R : Changes d X} {b : M → X → Backdrop d s r} {A : M → Shifts d X}
    {E : Set (Probe d s)}

def blocks (w : Presentation (Variables d) K η) (Q : M → Ultrafilter X)
    (b : M → X → Backdrop d s r) (A : M → Shifts d X) :=
  fun m => block (fun v => topValues w (Q m) (b m) (A m v))

def selectShift (A : M → Shifts d X) (v : M → GridIndex d) :=
  fun m => A m (v m)

theorem blocks_live [Finite w.topList] {v : M → GridIndex d}
    (hv : ∀ᶠ m in (P : Filter M), Live (v m)) :
    entries P (blocks w Q b A) v =
      range (topValues w (stack P Q) (batch b) (batch (selectShift A v))) := by
  rw [← top_stack]
  exact gather_congr (hv.mono fun _ hh => block_live hh)

theorem batch_add [Finite w.topList] (P : Ultrafilter M)
    (hw : Least w) (he : ProbeFamily w E) (hr : r = w.topList.ncard)
    (h : ∀ m, Sampling w E (Q m) R (b m) (A m))
    (v : M → GridIndex d) (i : Fin d) (a t : M → Axis) :
    entries P (blocks w Q b A) (changeAt v i (a+t)) ⊆ acl (field P (bases Q R K))
      (entries P (blocks w Q b A) (changeAt v i a) ∪
        entries P (blocks w Q b A) (changeAt v i t)) := by
  by_cases ha : ∀ᶠ m in (P : Filter M), a m ≠ 0
  · by_cases ht : ∀ᶠ m in (P : Filter M), t m ≠ 0
    · intro x hx
      have hc : ∀ᶠ m in (P : Filter M), Live (changeAt v i (a+t) m) := by
        filter_upwards [mem_gather.mp hx] with m hm
        by_contra hn
        unfold blocks at hm
        rw [block_zero _ _ hn] at hm
        exact hm
      have hv : ∀ᶠ m in (P : Filter M), Away (v m) i :=
        hc.mono fun _ hh => (valid_update.mp hh).1
      have hl (u : M → Axis) (hu : ∀ᶠ m in (P : Filter M), u m ≠ 0) :
          ∀ᶠ m in (P : Filter M), Live (changeAt v i u m) :=
        (hv.and hu).mono fun _ hh => valid_update.mpr hh
      rw [blocks_live hc] at hx
      rw [blocks_live (hl a ha),blocks_live (hl t ht)]
      have hrec := recover_stack (a := selectShift A (changeAt v i (a+t)))
        (fun m => (h m).clean) (fun m => (h m).split _)
        (hc.mono fun m hm => (h m).ready _ hm)
      exact hrec.axis_add he hw hr
        (split_stack (a := selectShift A (changeAt v i a)) fun m => (h m).split _)
        (split_stack (a := selectShift A (changeAt v i t)) fun m => (h m).split _)
        (i := i) (fun x => (h x.1).off (v x.1) i (a x.1) (t x.1) x.2)
        (fun x => (h x.1).add (v x.1) i (a x.1) (t x.1) x.2)
        (fun j => stack_eventually.mpr (Eventually.of_forall fun m =>
          (h m).test (changeAt v i a m) (changeAt v i t m) i j))
        (fun j => stack_eventually.mpr (Eventually.of_forall fun m =>
          (h m).test (changeAt v i t m) (changeAt v i t m) i j))
        base_rows hx
    have hz : ∀ᶠ m in (P : Filter M), ¬ t m ≠ 0 := Ultrafilter.compl_mem_iff_notMem.mpr ht
    refine Subset.trans ?_ (subset_union_left.trans subset_acl)
    apply gather_mono
    filter_upwards [hz] with m hm
    simp [changeAt,not_not.mp hm]
  have hz : ∀ᶠ m in (P : Filter M), ¬ a m ≠ 0 := Ultrafilter.compl_mem_iff_notMem.mpr ha
  refine Subset.trans ?_ (subset_union_right.trans subset_acl)
  apply gather_mono
  filter_upwards [hz] with m hm
  simp [changeAt,not_not.mp hm]

theorem array_of_sampling [Fintype w.topList] (P : Ultrafilter M)
    (hw : Least w) (he : ProbeFamily w E) (hr : r = w.topList.ncard)
    (h : ∀ m, Sampling w E (Q m) R (b m) (A m)) (j : Fin r) :
    ArrayLaw P (bases Q R K) (Fintype.card w.topList) (blocks w Q b A) :=
  ⟨fun m => (h m).inner hw he hr j, batch_add P hw he hr h⟩

end Pythagorean.Faces.Layer

