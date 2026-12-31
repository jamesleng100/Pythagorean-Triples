import Pythagorean.ReturnInteger
import Pythagorean.RationalLift

/-!
# A uniform finite list of possible returns

Lift the induced homomorphism modulo the errors. The discrepancy
from the lift takes values in a finitely generated group, where
it suffices to treat one integer coordinate at a time.
-/

noncomputable section

namespace Pythagorean.Bohr

open Labels Set

variable {G : Type} [CommGroup G] {f : D → G}

theorem returns_coordinates {J : Type} [Fintype J] {g : D → J → G}
    (h : ∀ j, Returns (fun q => g q j)) : Returns g := by
  classical
  let e (i : J) : G →* (J → G) := {
    toFun x j := if i = j then x else 1
    map_one' := by ext; simp
    map_mul' x y := by ext; simp; split <;> simp
  }
  have he : (fun q => ∏ i, e i (g q i)) = g := by
    funext q j
    rw [Finset.prod_apply]
    simp [e]
  rw [← he]
  exact Returns.product Finset.univ (fun i q => e i (g q i)) (fun i => (h i).map (e i))

theorem returns_fg [Group.FG G] (hf : FiniteDefect f) : Returns f := by
  classical
  obtain ⟨A,B,_,_,p,hp,e,⟨φ⟩⟩ := CommGroup.equiv_free_prod_prod_multiplicative_zmod G
  let H := fun a => Multiplicative (ZMod (p a ^ e a))
  have : ∀ a, NeZero (p a ^ e a) := fun a => ⟨pow_ne_zero _ (hp a).ne_zero⟩
  have : Finite (∀ a, H a) := by unfold H; infer_instance
  let χ (b : B) : G →* Multiplicative ℤ := {
    toFun v := (φ v).1 b
    map_one' := by rw [map_one]; rfl
    map_mul' v w := by rw [map_mul]; rfl
  }
  let g := fun q => (φ (f q)).1
  let t := fun q => (φ (f q)).2
  let left : (B → Multiplicative ℤ) →* G :=
    φ.symm.toMonoidHom.comp (MonoidHom.inl _ _)
  let right : (∀ a, H a) →* G := φ.symm.toMonoidHom.comp (MonoidHom.inr _ _)
  have hg : Returns g := returns_coordinates fun b => returns_integer (hf.map (χ b))
  have ht : Returns t := returns_finite (finite_univ.subset (subset_univ _))
  have he : (fun q => left (g q) * right (t q)) = f := by
    funext q
    change φ.symm (g q,1) * φ.symm (1,t q) = _
    rw [← map_mul]
    simpa only [Prod.mk_mul_mk,mul_one,one_mul] using φ.symm_apply_apply (f q)
  rw [← he]
  exact (hg.map left).mul (ht.map right)

theorem returns_defect (hf : FiniteDefect f) : Returns f := by
  classical
  obtain ⟨B,g,hg,_⟩ := hf.quotient
  let S := Subgroup.closure (B : Set G)
  let π := QuotientGroup.mk' S
  obtain ⟨k,hk⟩ := lift_rationals π (QuotientGroup.mk'_surjective S) g
  let w := fun q => f q / k q
  have hw (q) : w q ∈ S := by
    apply (QuotientGroup.eq_one_iff _).mp
    change π (f q / k q) = 1
    rw [map_div,hk,hg]
    exact div_self' _
  have hd : FiniteDefect w := by
    obtain ⟨L,hL⟩ := hf
    refine ⟨L,fun q r => ?_⟩
    obtain ⟨b,hb,he⟩ := hL q r
    refine ⟨b,hb,?_⟩
    unfold w
    rw [he,map_mul]
    simp only [div_eq_mul_inv,mul_inv_rev]
    ac_rfl
  have ht := returns_fg (hd.restrict_range S hw)
  have h := (ht.map S.subtype).mul (returns_hom k)
  change Returns (fun q => f q / k q * k q) at h
  simpa only [div_mul_cancel] using h

end Pythagorean.Bohr

