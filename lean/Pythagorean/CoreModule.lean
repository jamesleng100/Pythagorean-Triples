import Pythagorean.Profiles

/-!
# The fixed subgroup of the common kernel core

It is convenient to work on all labels fixed by the common core.
No choice of generators or quotient presentation for that subgroup
is needed. Each designated lift commutes there with the kernel.
-/

noncomputable section

namespace Pythagorean.Labels

variable {A H Λ : Type} [AddCommGroup A] [Group H] [CommGroup Λ]
  {σ : H →* Λ} {R : H →* AddAut A} {t : A} {g d : H}

def fixedGroup (R : H →* AddAut A) (C : Set H) : AddSubgroup A where
  carrier := {x | ∀ k ∈ C, R k x = x}
  zero_mem' := fun _ _ => map_zero _
  add_mem' := by
    intro x y hx hy k hk
    rw [map_add,hx k hk,hy k hk]
  neg_mem' := by
    intro x hx k hk
    rw [map_neg,hx k hk]

abbrev coreGroup (σ : H →* Λ) (R : H →* AddAut A) (t : A) :=
  fixedGroup R (kernelCore σ R t)

theorem mem_coreGroup {x : A} (hx : kernelCore σ R x = kernelCore σ R t) :
    x ∈ coreGroup σ R t := by
  intro k hk
  rw [← hx] at hk
  exact (core_sub σ _ hk).2

theorem fixedGroup_stable {C : Set H} {x : A} (hg : g ∈ coreStab C)
    (hx : x ∈ fixedGroup R C) : R g x ∈ fixedGroup R C := by
  intro k hk
  have hh : g⁻¹*k*g ∈ C := by
    change k ∈ conjugate g C
    rw [show conjugate g C = C from hg]
    exact hk
  have h := congrArg (R g) (hx _ hh)
  change (R g * R (g⁻¹*k*g)) x = _ at h
  rw [← map_mul,← mul_assoc,mul_inv_cancel_left,map_mul] at h
  exact h

theorem same_on_coreGroup {x : A} (hx : x ∈ coreGroup σ R t)
    (h : d⁻¹*g ∈ kernelCore σ R t) : R g x = R d x := by
  have e := congrArg (R d) (hx _ h)
  change (R d * R (d⁻¹*g)) x = _ at e
  rwa [← map_mul,mul_inv_cancel_left] at e

theorem commutes_on_coreGroup (hg : g ∈ centralLifts σ R t) (hd : σ d = 1)
    {x : A} (hx : x ∈ coreGroup σ R t) : R g (R d x) = R d (R g x) := by
  have hc : d⁻¹*(g*d*g⁻¹) ∈ kernelCore σ R t := code_eq.mp (hg.2 ⟨d,hd⟩)
  have e := same_on_coreGroup (fixedGroup_stable hg.1 hx) hc
  change (R (g*d*g⁻¹) * R g) x = _ at e
  rw [← map_mul,inv_mul_cancel_right,map_mul] at e
  exact e

def onCore (σ : H →* Λ) (R : H →* AddAut A) (t : A) :
    coreStab (kernelCore σ R t) →* AddAut (coreGroup σ R t) where
  toFun g := {
    toFun x := ⟨R g.val x.val, fixedGroup_stable g.2 x.2⟩
    invFun x := ⟨R g.val⁻¹ x.val, fixedGroup_stable (Subgroup.inv_mem _ g.2) x.2⟩
    left_inv x := by
      apply Subtype.ext
      change (R g.val⁻¹ * R g.val) x.val = x.val
      rw [← map_mul,inv_mul_cancel,map_one]
      rfl
    right_inv x := by
      apply Subtype.ext
      change (R g.val * R g.val⁻¹) x.val = x.val
      rw [← map_mul,mul_inv_cancel,map_one]
      rfl
    map_add' x y := Subtype.ext (map_add (R g.val) _ _)
  }
  map_one' := by
    apply AddEquiv.ext
    intro x
    apply Subtype.ext
    change R 1 x.val = x.val
    rw [map_one]
    rfl
  map_mul' g j := by
    apply AddEquiv.ext
    intro x
    apply Subtype.ext
    change R (g.val*j.val) x.val = R g.val (R j.val x.val)
    rw [map_mul]
    rfl

end Pythagorean.Labels
