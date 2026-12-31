import Pythagorean.TwoSamples

/-!
# Factoring the module action through the common annihilator
-/

noncomputable section

namespace Pythagorean.Commuting

variable {R S M : Type} [CommRing R] [CommRing S] [AddCommGroup M] [Module R M]

theorem module_lift (f : R →+* S) (hf : Function.Surjective f)
    (hc : ∀ a b, f a = f b → ∀ v : M, a • v = b • v) :
    ∃ _ : Module S M, ∀ (a : R) (v : M), f a • v = a • v := by
  choose g hg using hf
  let _ : Module S M := {
    smul := fun s v => g s • v
    one_smul := fun v => (hc _ 1 ((hg 1).trans (map_one f).symm) v).trans (one_smul R v)
    mul_smul := fun a b v => (hc (g (a*b)) (g a * g b) (by rw [hg,map_mul,hg,hg]) v).trans
      (mul_smul _ _ _)
    smul_zero := fun s => smul_zero (g s)
    smul_add := fun s a b => smul_add (g s) a b
    add_smul := fun a b v => (hc (g (a+b)) (g a + g b) (by rw [hg,map_add,hg,hg]) v).trans
      (add_smul _ _ _)
    zero_smul := fun v => (hc _ 0 ((hg 0).trans (map_zero f).symm) v).trans (zero_smul R v)
  }
  exact ⟨inferInstance,fun a v => hc _ a (hg (f a)) v⟩

def killedBy (M : Type) [AddCommGroup M] [Module R M] (I : Ideal R) : Submodule R M where
  carrier := {v | ∀ r ∈ I, r • v = 0}
  zero_mem' := fun _ _ => smul_zero _
  add_mem' := by
    intro a b ha hb r hr
    rw [smul_add,ha r hr,hb r hr,add_zero]
  smul_mem' := by
    intro a b hb r hr
    rw [smul_comm r,hb r hr,smul_zero]

theorem Common.killed {I : Ideal R} {v : M} (h : Common I v) : v ∈ killedBy M I :=
  fun r hr => (h.iff_zero r).mp hr

theorem effective_module (M : Type) [AddCommGroup M] [Module R M] (I : Ideal R) :
    ∃ _ : Module (R ⧸ I) (killedBy M I), ∀ (a : R) (v : killedBy M I),
      Ideal.Quotient.mk I a • v = a • v := by
  apply module_lift _ Ideal.Quotient.mk_surjective
  intro a b he v
  apply Subtype.ext
  change a • v.val = b • v.val
  rw [← sub_eq_zero,← sub_smul]
  exact v.property _ (Ideal.Quotient.eq.mp he)

end Pythagorean.Commuting

