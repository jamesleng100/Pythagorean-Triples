import Pythagorean.ShiftRows

/-!
# Comparing two multiplicative dilations of the outputs

The factors can vary with an outer parameter. Both must be constant
when a single vector of the sample changes.
-/

noncomputable section

namespace Pythagorean.Faces

open Set Function Filter

variable {d s r : ℕ} {X K : Type} [Field K] {η : D →* Kˣ}
    {w : Presentation (Variables d) K η} {Q : Ultrafilter X}
    {R : Changes d X} {b b' : X → Backdrop d s r} {a t : Shift d X}

def labelArg (b : X → Backdrop d s r) (a : Shift d X) (j : Fin r) (x : X) :=
  (b x).z j + ∑ i, ((b x).x + a x) i

theorem output_scale (η : D →* Kˣ) (Q : Ultrafilter X) (l n : X → ℤ)
    (j : Fin r) (he : ∀ x, n x * labelArg b a j x = l x * labelArg b' t j x) :
    sampleMap Q (atInteger η ∘ n) * outputValues η Q b a j =
      sampleMap Q (atInteger η ∘ l) * outputValues η Q b' t j := by
  unfold outputValues
  simp only [comp_apply,← map_mul]
  apply congrArg (sampleMap Q)
  funext x
  simp only [Pi.mul_apply,comp_apply,outputs,shifted,row_sum,← atInteger_mul]
  exact congrArg (atInteger η) (he x)

theorem RecoverRows.dilation (hw : Least w) (hr : r = w.topList.ncard)
    (ha : RecoverRows w Q R b a) (ht : RecoverRows w Q R b' t)
    {B : Subfield (Values Q K)} (hB : Generated Q (Missing R K) ≤ B)
    (l n : X → ℤ) (hn : ∀ x, n x ≠ 0)
    (hl' : atInteger η ∘ l ∈ Missing R K) (hn' : atInteger η ∘ n ∈ Missing R K)
    (he : ∀ j x, n x * labelArg b a j x = l x * labelArg b' t j x) :
    range (topValues w Q b a) ⊆ acl B (range (topValues w Q b' t)) := by
  refine (ha.reverse hw hr hB).trans (acl_trans ?_)
  rintro _ ⟨j,rfl⟩
  have hv : sampleMap Q (atInteger η ∘ n) ≠ 0 := by
    intro hz
    obtain ⟨x,hx⟩ := (zero_at_sample.mp hz).exists
    exact atInteger_nonzero η (hn x) hx
  have hh := output_scale η Q l n j (he j)
  have hx := congrArg (fun z => (sampleMap Q (atInteger η ∘ n))⁻¹ * z) hh
  simp only [inv_mul_cancel_left₀ hv] at hx
  let A := aclField B (range (topValues w Q b' t))
  rw [hx]
  apply mem_aclField.mp
  have hle : B ≤ A := fun _ h => mem_aclField.mpr (mem_acl_base h)
  exact A.mul_mem (A.inv_mem (hle (hB (mem_generated Q hn'))))
    (A.mul_mem (hle (hB (mem_generated Q hl'))) (mem_aclField.mpr (ht.output hB j)))

end Pythagorean.Faces

