import Pythagorean.ImageCorrection

/-!
# Moving the correction back to the original lifts and labels
-/

noncomputable section

namespace Pythagorean.Labels

open Recovery

variable {k H A Λ ι : Type} [Field k] [Group H] [AddCommGroup A] [CommGroup Λ]
  {σ : H →* Λ} {R : H →* AddAut A} {l m : D → H} {x z t : A}
  {u : ι → Weights} {P : Ultrafilter ι}

theorem Fixes.shift {c : H} (hf : Fixes (R c) x z t) (hc : CentralKernel σ R)
    (he : σ c = 1) (a b : H) : Fixes (R c) (R a x) (R b z) t := by
  have hh (j) (v) (hv : R c v = v) : R c (R j v) = R j v := by
    change (R c * R j) v = _
    rw [(hc.commutes j c he).symm.eq]
    exact congrArg (R j) hv
  exact ⟨hh _ _ hf.1,hh _ _ hf.2.1,hf.2.2⟩

theorem Patch.recover (hc : CentralKernel σ R) (ha : Adjusts l m) (a b : H)
    (h : Patch R m (R a x) (R b z) t) : Patch R l x z t := by
  obtain ⟨j,hj,hx,hz,ht⟩ := h
  have hh (d : H) (v : A) (hv : R d v ∈ commutingPart R j) : v ∈ commutingPart R j := by
    have h₀ := hc.stable (d⁻¹) hv
    change (R (d⁻¹) * R d) v ∈ _ at h₀
    rw [← map_mul,inv_mul_cancel,map_one] at h₀
    exact h₀
  exact ⟨j,ha.trans hj,hh _ _ hx,hh _ _ hz,ht⟩

theorem Patch.lift_generated
    (h : Patch (R.comp (generated m).subtype) (lifts m) x z t) :
    Patch R m x z t := by
  obtain ⟨j,hj,hx,hz,ht⟩ := h
  let j' := fun q => (generated m).subtype (j q)
  have hh (v : A) (hv : v ∈ commutingPart (R.comp (generated m).subtype) j) :
      v ∈ commutingPart R j' := by
    rw [mem_commutingPart] at hv ⊢
    exact hv
  exact ⟨j',hj.embed (generated m).subtype (fun _ => rfl),hh _ hx,hh _ hz,hh _ ht⟩

theorem LinearOver.patch [Module k A] (h : LinearOver k R)
    (hd : DiffuseQuotients u P) (hu : UniformQuotients u P)
    (hc : CentralKernel σ R) (ha : Adjusts l m) (hm : CentralDefect R m)
    (hs : ¬ Rare u P (exactEvent R l x z t))
    (hf : ∀ c : H, σ c = 1 → ∃ n : ℕ, (n:k) ≠ 0 ∧ Fixes (R (c^n)) x z t) :
    Patch R l x z t := by
  obtain ⟨a,b,hs'⟩ := ha.survives hs
  apply Patch.recover hc ha a b
  apply Patch.lift_generated
  have h' : LinearOver k (R.comp (generated m).subtype) := fun g => h g.val
  apply h'.patch_generated hd hu (hc.subgroup _) hm.lifts (generates_lifts m) hs'
  intro c he
  obtain ⟨n,hn,hev⟩ := hf c.val he
  exact ⟨n,hn,hev.shift hc (by rw [map_pow,show σ c.val = 1 from he,one_pow]) a b⟩

end Pythagorean.Labels
