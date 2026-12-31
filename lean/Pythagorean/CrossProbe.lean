import Pythagorean.MissingBlocks

/-!
# Recovering the sum on one axis by probing a second point

Both probe points have the same shifted last coordinate. The test at
the first point has the same sum as the slide at the second point.
-/

noncomputable section

namespace Pythagorean.Faces

open Set Function Filter

variable {d s : ℕ} {X K : Type} [Field K] {η : D →* Kˣ}
  {w : Presentation (Variables d) K η} {Q : Ultrafilter X}
  {R : Changes d X} {i : Fin d} {u v : X → Probe d s}

structure Cross (R : Changes d X) (i : Fin d) (u v : X → Probe d s) : Prop where
  off : ∀ j k, k ≠ i → SeparatedAt R k (Probe.places i j ∘ u)
  scale : FixedAt R i (fun x => (u x).N)
  fixed : ∀ j k, FixedAt R i (fun x => (Probe.test i j (u x)).2 (some k))
  slide : ∀ j k, SeparatedAt R k (Probe.slide i j ∘ v)
  same : ∀ x, (u x).z = (v x).z
  replace : ∀ x j, update (u x).x i ((u x).a i j) = update (v x).x i ((v x).a i j)

namespace Cross

variable (h : Cross R i u v) {E : Set (Probe d s)}
  {B : Subfield (Values Q K)} {T : Set (Values Q K)}
include h

theorem equal_output (η : D →* Kˣ) (j : Fin s) :
    sumValue η ∘ Probe.test i j ∘ u = sumValue η ∘ Probe.slide i j ∘ v := by
  funext x
  simp only [comp_apply,Probe.test,Probe.slide,row_sum,h.replace,h.same,sum_replace]
  congr 1
  abel

theorem retained (hB : Generated Q (Missing R K) ≤ B)
    (hu : ∀ f : w.topList, sampleMap Q (inputs w (Probe.main ∘ u) f) ∈ acl B T)
    (j : Option (Fin s)) (f : Sample (Variables d) → K) (hf : f ∈ w.S)
    (hi : ¬ Omits (some i) f) :
    sampleMap Q (f ∘ Probe.places i j ∘ u) ∈ acl B T := by
  by_cases he : ∃ k, Omits (some k) f
  · obtain ⟨k,hk⟩ := he
    have hn : k ≠ i := fun e => hi (e ▸ hk)
    exact mem_acl_base (hB (mem_generated Q (Missing.side hk (h.off j k hn))))
  let g : w.topList := ⟨f,hf,he⟩
  cases j with
  | none => exact hu g
  | some l =>
    exact mem_acl_base (hB (mem_generated Q
      (Missing.top (u := Probe.test i l ∘ u) g h.scale (h.fixed l))))

theorem recover (hw : ProbeFamily w E) (hB : Generated Q (Missing R K) ≤ B)
    (he : ∀ᶠ x in (Q : Filter X), u x ∈ E) (he' : ∀ᶠ x in (Q : Filter X), v x ∈ E)
    (hu : ∀ f : w.topList, sampleMap Q (inputs w (Probe.main ∘ u) f) ∈ acl B T)
    (hv : ∀ f : w.topList, sampleMap Q (inputs w (Probe.main ∘ v) f) ∈ acl B T) :
    sampleMap Q (sumValue η ∘ Probe.main ∘ u) ∈ acl B T := by
  apply hw.eliminate i Q u he B T (h.retained hB hu)
  intro j
  rw [h.equal_output]
  refine Missing.output hB (he'.mono fun x hx => hw.slide _ hx i j) (h.slide j) ?_
  intro f
  have hh : inputs w (Probe.slide i j ∘ v) f = inputs w (Probe.main ∘ v) f :=
    funext fun x => row_top f (v x).N (v x).x _ _
  rw [hh]
  exact hv f

end Cross

end Pythagorean.Faces

