import Pythagorean.ShiftCross

/-!
# Recovering a shift with a sum in one coordinate

Only the final row needs reversal. The two summands supply top
entries directly to the elimination argument.
-/

noncomputable section

namespace Pythagorean.Faces

open Function Filter Set

variable {d s r : ℕ} {X K : Type} [Field K] {η : D →* Kˣ}
    {w : Presentation (Variables d) K η} {Q : Ultrafilter X}
    {R : Changes d X} {b : X → Backdrop d s r} {a t c : Shift d X} {i : Fin d}

theorem added_output (η : D →* Kˣ)
    (hc : ∀ x, c x = update (a x) i (a x i + t x i)) (j : Fin r) :
    outputs η (shifted b c) j = sumValue η ∘ Probe.main ∘ testPoint b a t i j := by
  funext x
  simp only [outputs,shifted,Probe.main,testPoint,comp_apply,row_sum,Pi.add_apply,Finset.sum_add_distrib,
    hc,sum_replace]
  congr 1
  abel

theorem RecoverRows.axis_add {E : Set (Probe d s)} (he : ProbeFamily w E) (hw : Least w)
    (hr : r = w.topList.ncard) (h : RecoverRows w Q R b c)
    (ha : SplitShift R a) (ht : SplitShift R t)
    (ha' : ∀ x k, k ≠ i → a x k = t x k)
    (hc : ∀ x, c x = update (a x) i (a x i + t x i))
    (hu : ∀ j, ∀ᶠ x in (Q : Filter X), testPoint b a t i j x ∈ E)
    (hv : ∀ j, ∀ᶠ x in (Q : Filter X), testPoint b t t i j x ∈ E)
    {B : Subfield (Values Q K)} (hB : Generated Q (Missing R K) ≤ B) :
    range (topValues w Q b c) ⊆
      acl B (range (topValues w Q b a) ∪ range (topValues w Q b t)) := by
  refine (h.reverse hw hr hB).trans (acl_trans ?_)
  rintro _ ⟨j,rfl⟩
  change sampleMap Q (outputs η (shifted b c) j) ∈ _
  rw [added_output η hc]
  apply (shift_cross h.clean ha ht ha' j).recover he hB (hu j) (hv j)
  · intro f
    rw [test_input]
    exact subset_acl (Or.inl (mem_range_self f))
  intro f
  rw [test_input]
  exact subset_acl (Or.inr (mem_range_self f))

end Pythagorean.Faces

