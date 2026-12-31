import Pythagorean.BatchArray
import Pythagorean.ShiftDilation
import Pythagorean.GatherDilation

/-!
# Simultaneous dilation of all the axes on the stacked sample
-/

noncomputable section

namespace Pythagorean.Faces.Layer

open Set Function Filter

variable {d s r : ℕ} {M X K : Type} [Field K] {η : D →* Kˣ}
    {w : Presentation (Variables d) K η} {P : Ultrafilter M} {Q : M → Ultrafilter X}
    {R : Changes d X} {b c : M → X → Backdrop d s r} {A : M → Shifts d X}
    {E : Set (Probe d s)}

theorem same_top {a : Shift d (M × X)}
    (hb : ∀ m x, (b m x).N = (c m x).N ∧ (b m x).x = (c m x).x) :
    topValues w (stack P Q) (batch b) a = topValues w (stack P Q) (batch c) a := by
  have he : raw (batch b) a = raw (batch c) a := by
    funext x
    simp only [raw,batch,(hb x.1 x.2).1,(hb x.1 x.2).2]
  rw [topValues,he]
  rfl

theorem batch_dilation [Finite w.topList] (P : Ultrafilter M) (i : Fin d)
    (hw : Least w) (hr : r = w.topList.ncard)
    (h : ∀ m, Sampling w E (Q m) R (b m) (A m))
    (h' : ∀ m, Sampling w E (Q m) R (c m) (A m))
    (hb : ∀ m x, (b m x).N = (c m x).N ∧ (b m x).x = (c m x).x)
    {n l : M → ℕ} (hn : ∀ m, 0 < n m) (hl : ∀ m, 0 < l m)
    (he : ∀ m v j x, (n m : ℤ) * labelArg (b m) (A m (l m • v)) j x =
      (l m : ℤ) * labelArg (c m) (A m (n m • v)) j x)
    (v : M → GridIndex d) (hv : ∀ m, Live (v m)) :
    entries P (blocks w Q b A) (ArrayLaw.allAxes v l) ⊆ acl (field P (bases Q R K))
      (entries P (blocks w Q b A) (ArrayLaw.allAxes v n)) := by
  have hi (u : M → ℕ) (hu : ∀ m, 0 < u m) (m : M) : Live (ArrayLaw.allAxes v u m) :=
    fun k => AxisSystem.multiple_ne (hv m k) (hu m)
  rw [blocks_live (Eventually.of_forall (hi l hl)),blocks_live (Eventually.of_forall (hi n hn)),
    same_top (a := batch (selectShift A (ArrayLaw.allAxes v n))) hb]
  have h₁ := recover_stack (P := P) (a := selectShift A (ArrayLaw.allAxes v l))
    (fun m => (h m).clean) (fun m => (h m).split _)
    (Eventually.of_forall fun m => (h m).ready _ (hi l hl m))
  have h₂ := recover_stack (P := P) (a := selectShift A (ArrayLaw.allAxes v n))
    (fun m => (h' m).clean) (fun m => (h' m).split _)
    (Eventually.of_forall fun m => (h' m).ready _ (hi n hn m))
  exact h₁.dilation hw hr h₂ base_rows (fun x => l x.1) (fun x => n x.1)
    (fun x => Int.natCast_ne_zero.mpr (hn x.1).ne')
    ⟨i,fun x y e => congrArg (fun m => atInteger η (l m)) e.1⟩
    ⟨i,fun x y e => congrArg (fun m => atInteger η (n m)) e.1⟩
    (fun j x => he x.1 (v x.1) j x.2)

end Pythagorean.Faces.Layer

