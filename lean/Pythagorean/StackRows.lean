import Pythagorean.Sampling
import Pythagorean.LayerLine

/-!
# Stacking the row recovery argument

Only the rows where the target is live have to admit recovery.
The relation on the stack preserves the outer index.
-/

noncomputable section

namespace Pythagorean.Faces.Layer

open Set Function Filter

variable {d s r : ℕ} {M X K : Type} [Field K] {η : D →* Kˣ}
    {w : Presentation (Variables d) K η} {P : Ultrafilter M} {Q : M → Ultrafilter X}
    {R : Changes d X} {b : M → X → Backdrop d s r} {a : M → Shift d X}

def parallel (M : Type) (R : Changes d X) : Changes d (M × X) :=
  fun i x y => x.1 = y.1 ∧ R i x.2 y.2

def batch {Y : Type} (f : M → X → Y) := fun x : M × X => f x.1 x.2

def bases (Q : M → Ultrafilter X) (R : Changes d X) (K : Type) [Field K] : Fields Q K :=
  fun m => sectionField (Q m) R K

omit [Field K] in
theorem missing_sections (m : M) :
    sectionAt m (Missing (parallel M R) K) ⊆ Missing R K := by
  rintro _ ⟨f,⟨i,hi⟩,rfl⟩
  exact ⟨i,fun x y h => hi (m,x) (m,y) ⟨rfl,h⟩⟩

theorem base_rows :
    Generated (stack P Q) (Missing (parallel M R) K) ≤ field P (bases Q R K) :=
  base_stack fun f hf => Eventually.of_forall fun m =>
    le_constants (mem_generated (Q m) (missing_sections m ⟨f,hf,rfl⟩))

theorem clean_stack (hb : ∀ m, Clean R (b m)) : Clean (parallel M R) (batch b) := by
  rintro i ⟨m,x⟩ ⟨n,y⟩ ⟨he,h⟩
  change m = n at he
  subst n
  exact hb m i x y h

theorem split_stack (ha : ∀ m, SplitShift R (a m)) :
    SplitShift (parallel M R) (batch a) := by
  rintro i k hk ⟨m,x⟩ ⟨n,y⟩ ⟨he,h⟩
  change m = n at he
  subst n
  exact ha m i k hk x y h

theorem recover_stack (hb : ∀ m, Clean R (b m)) (ha : ∀ m, SplitShift R (a m))
    (h : ∀ᶠ m in (P : Filter M), RecoverRows w (Q m) R (b m) (a m)) :
    RecoverRows w (stack P Q) (parallel M R) (batch b) (batch a) where
  clean := clean_stack hb
  split := split_stack ha
  inside j := stack_eventually.mpr (h.mono fun _ hm => hm.inside j)
  freeze := by
    intro j
    apply CanFreeze.stack
    filter_upwards [h] with m hm
    refine (hm.freeze j).mono (missing_sections m) ?_
    rintro _ ⟨_,⟨k,hk,rfl⟩,rfl⟩
    exact ⟨k,hk,rfl⟩

theorem top_stack [Finite w.topList] (P : Ultrafilter M) :
    gather P (fun m => range (topValues w (Q m) (b m) (a m))) =
      range (topValues w (stack P Q) (batch b) (batch a)) := by
  rw [gather_range]
  apply congrArg Set.range
  funext f
  apply eq_iff.mpr
  have he := cut_read (P := P) (Q := Q) (inputs w (raw (batch b) (batch a)) f)
  exact ((cut_pack P (fun m => topValues w (Q m) (b m) (a m) f)).and he).mono
    fun _ hh => hh.1.trans hh.2.symm

end Pythagorean.Faces.Layer

