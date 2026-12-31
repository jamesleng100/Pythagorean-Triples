import Pythagorean.SecondQuotient
import Pythagorean.Isotropic

/-!
# An infinite abelian group of bounded exponent has uncountably many
# characters of some prime order
-/

noncomputable section

namespace Pythagorean.Recovery

variable {G H : Type} [CommGroup G] [CommGroup H]

theorem module_dual [Infinite G] {p : ℕ} [Fact p.Prime] [Module (ZMod p) (Additive G)] :
    Uncountable (G →* Cyclic p) := by
  classical
  let I := Module.Free.ChooseBasisIndex (ZMod p) (Additive G)
  let b : Module.Basis I (ZMod p) (Additive G) := Module.Free.chooseBasis _ _
  have : Infinite I := by
    by_contra! hf
    let _ : Fintype I := Fintype.ofFinite _
    have : Finite G := Finite.of_injective (fun x : G => b.equivFun (Additive.ofMul x))
      (fun _ _ he => congrArg Additive.toMul (b.equivFun.injective he))
    exact not_finite G
  let j := Infinite.natEmbedding I
  have : Uncountable (I → ZMod p) := by
    rw [uncountable_iff_forall_not_surjective]
    intro f hf
    let g := fun i => f (Function.invFun j i) i + 1
    obtain ⟨n,hn⟩ := hf g
    have he := congrFun hn (j n)
    unfold g at he
    rw [Function.leftInverse_invFun j.injective n] at he
    exact zero_ne_one (add_left_cancel ((add_zero (f n (j n))).trans he))
  let F := fun a : I → ZMod p => (show G →* Cyclic p from {
    toFun x := Multiplicative.ofAdd (b.constr (ZMod p) a (Additive.ofMul x))
    map_one' := by simp
    map_mul' x y := by simp
  })
  have hi : Function.Injective F := by
    intro a a' he
    funext i
    have hh : b.constr (ZMod p) a (b i) = b.constr (ZMod p) a' (b i) :=
      congrArg Multiplicative.toAdd (DFunLike.congr_fun he (b i).toMul)
    rwa [b.constr_basis,b.constr_basis] at hh
  exact hi.uncountable

theorem dual_uncountable [Infinite G] {p : ℕ} (hp : p.Prime) (h : ∀ x : G, x^p = 1) :
    Uncountable (G →* Cyclic p) := by
  have : Fact p.Prime := ⟨hp⟩
  let _ : Module (ZMod p) (Additive G) :=
    AddCommGroup.zmodModule (fun x : Additive G =>
      show p • x = 0 from congrArg Additive.ofMul (h x.toMul))
  exact module_dual

theorem dual_pull {p : ℕ} (η : G →* H) (h : Function.Surjective η)
    (hu : Uncountable (H →* Cyclic p)) : Uncountable (G →* Cyclic p) := by
  have hi : Function.Injective (fun f : H →* Cyclic p => f.comp η) := by
    intro f g he
    apply MonoidHom.ext
    intro x
    obtain ⟨y,rfl⟩ := h x
    exact DFunLike.congr_fun he y
  exact hi.uncountable

theorem BoundedExponent.prime_dual [Infinite G] (h : BoundedExponent G) :
    ∃ p : ℕ, p.Prime ∧ Uncountable (G →* Cyclic p) := by
  classical
  obtain ⟨n,hn,he⟩ := h
  induction n using Nat.strong_induction_on generalizing G with
  | h n ih =>
    have h₁ : n ≠ 1 := by
      rintro rfl
      obtain ⟨g,hg⟩ := exists_ne (1 : G)
      exact hg (by simpa using he g)
    obtain ⟨p,hp,d,hd⟩ := Nat.exists_prime_and_dvd h₁
    let f : G →* G := {toFun x := x^p,map_one' := one_pow _,map_mul' x y := mul_pow x y _}
    let K := f.range
    by_cases hf : Finite (G ⧸ K)
    · have : Infinite K := by
        by_contra! hk
        have : Finite G := ProjectiveAction.finite_of_subgroup K
        exact not_finite G
      have hd' : 0 < d := Nat.pos_of_ne_zero (by intro h₀; simp [hd,h₀] at hn)
      have hlt : d < n := by rw [hd]; simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt hd'
      have hj (y : K) : y^d = 1 := by
        obtain ⟨y,x,rfl⟩ := y
        apply Subtype.ext
        change (x^p)^d = 1
        rw [← pow_mul,← hd,he]
      obtain ⟨q,hq,hu⟩ := ih d hlt hd' hj
      exact ⟨q,hq,dual_pull f.rangeRestrict (fun ⟨_,x,hx⟩ => ⟨x,Subtype.ext hx⟩) hu⟩
    · have : Infinite (G ⧸ K) := not_finite_iff_infinite.mp hf
      have hj (y : G ⧸ K) : y^p = 1 := by
        obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective K y
        rw [← map_pow]
        exact (QuotientGroup.eq_one_iff _).mpr ⟨x,rfl⟩
      exact ⟨p,hp,dual_pull (QuotientGroup.mk' K) (QuotientGroup.mk'_surjective K)
        (dual_uncountable hp hj)⟩

end Pythagorean.Recovery
