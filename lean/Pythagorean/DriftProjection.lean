import Pythagorean.DriftThin

/-!
# A common choice of logarithmic frequency for all characters

Quotient out phases tending to one away from sparse prime sets.
The powers form an embedded copy of the additive reals, so divisibility
extends its inverse to a homomorphism on the entire quotient.
-/

noncomputable section

namespace Pythagorean.Drift

open Concentration

structure Projection where
  get : Phase → ℝ
  mul : ∀ χ ψ, get (χ*ψ) = get χ + get ψ
  vanishes : ∀ χ ∈ thin, get χ = 0
  arch : ∀ t, get (power t) = t

def embed : ℝ →+ Additive (Phase ⧸ thin) where
  toFun t := Additive.ofMul (QuotientGroup.mk' thin (power t))
  map_zero' := by rw [power_zero,map_one]; rfl
  map_add' t s := by rw [power_add,map_mul]; rfl

theorem embed_injective : Function.Injective embed := by
  intro x y h
  have he : embed (x-y) = 0 := by rw [map_sub,h,sub_self]
  have he' : QuotientGroup.mk' thin (power (x-y)) = 1 := congrArg Additive.toMul he
  exact sub_eq_zero.mp (power_thin ((QuotientGroup.eq_one_iff _).mp he'))

theorem exists_projection : Nonempty Projection := by
  obtain ⟨L,hL⟩ := (Module.Baer.of_divisible ℝ).extension_property_addMonoidHom
    embed embed_injective (AddMonoidHom.id ℝ)
  refine ⟨⟨fun χ => L (Additive.ofMul (QuotientGroup.mk' thin χ)),?_,?_,?_⟩⟩
  · intro χ ψ
    rw [map_mul]
    exact map_add L (Additive.ofMul _) (Additive.ofMul _)
  · intro χ hχ
    have he : QuotientGroup.mk' thin χ = 1 := (QuotientGroup.eq_one_iff _).mpr hχ
    rw [he]
    exact map_zero L
  exact fun t => DFunLike.congr_fun hL t

namespace Projection

variable (A : Projection) {ι : Type}

@[simp] theorem one : A.get 1 = 0 := A.vanishes _ thin.one_mem

theorem div (χ ψ : Phase) : A.get (χ / ψ) = A.get χ - A.get ψ := by
  rw [eq_sub_iff_add_eq,← A.mul,div_mul_cancel]

theorem torsion {χ : Phase} {m : ℕ} (hm : 0 < m) (hχ : χ^m = 1) : A.get χ = 0 := by
  have hp (n : ℕ) : A.get (χ^n) = n * A.get χ := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ,A.mul,ih,Nat.cast_succ,add_mul,one_mul]
  have he := hp m
  rw [hχ,A.one] at he
  exact (mul_eq_zero.mp he.symm).resolve_left (Nat.cast_ne_zero.mpr hm.ne')

theorem constant (d : Signal.Data ι) (h : A.get d.χ = 0) (x : ℝ) :
    d.value x = d.value 0 := by
  by_cases hv : d.value 0 = 0
  · have he := d.norm_value x
    rw [hv,norm_zero,norm_eq_zero] at he
    exact he.trans hv.symm
  obtain ⟨t,ht,he⟩ := parameter d hv
  have hz := A.vanishes _ (signal_thin d hv)
  rw [A.div,ht,A.arch,h,zero_sub,neg_eq_zero] at hz
  rw [he x,hz,zero_mul]
  simp [wave]

theorem unit {Q : ℕ} [NeZero Q] (ξ : (ZMod Q)ˣ →* Circle) (j : D →* (ZMod Q)ˣ) :
    A.get (ξ.comp j) = 0 := by
  apply A.torsion (m := Nat.card ((ZMod Q)ˣ)) Nat.card_pos
  apply MonoidHom.ext
  intro q
  rw [MonoidHom.pow_apply,MonoidHom.comp_apply,← map_pow,pow_card_eq_one',map_one,
    MonoidHom.one_apply]

end Projection

end Pythagorean.Drift

