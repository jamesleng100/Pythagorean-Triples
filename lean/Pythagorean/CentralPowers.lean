import Pythagorean.CentralAction

/-!
# A common power of all the operators is central
-/

noncomputable section

namespace Pythagorean.Labels

open Set

variable {A H Λ : Type} [AddCommGroup A] [Group H] [CommGroup Λ]
  {σ : H →* Λ} {R : H →* AddAut A}

theorem CentralKernel.exponent (hc : CentralKernel σ R) :
    ∃ e : ℕ, 0 < e ∧ ∀ d, σ d = 1 → R d ^ e = 1 := by
  obtain ⟨B,hB⟩ := hc.finite
  let K := σ.ker.map R
  have hf : (K : Set (AddAut A)).Finite := by
    apply B.finite_toSet.subset
    rintro _ ⟨d,hd,rfl⟩
    exact hB d hd
  have : Finite K := hf.to_subtype
  refine ⟨Nat.card K,Nat.card_pos,?_⟩
  intro d hd
  let a : K := ⟨R d,⟨d,hd,rfl⟩⟩
  exact congrArg Subtype.val (pow_card_eq_one' (x := a))

theorem central_pow_formula {G : Type} [Group G] {x y c : G}
    (h : x*y = c*y*x) (hc : Commute y c) (n : ℕ) :
    x * y^n = c^n * y^n * x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,pow_succ,← mul_assoc,ih,mul_assoc _ x,h]
    calc
      c^n * y^n * (c*y*x) = c^n * (y^n*c) * y * x := by simp only [mul_assoc]
      _ = _ := by rw [(hc.pow_left n).eq]; simp only [mul_assoc]

theorem CentralKernel.powers (hc : CentralKernel σ R) :
    ∃ e : ℕ, 0 < e ∧ ∀ d g, Commute (R g) (R (d^e)) := by
  obtain ⟨e,he,h⟩ := hc.exponent
  refine ⟨e,he,?_⟩
  intro d g
  let c := g*d*g⁻¹*d⁻¹
  have h₀ : σ c = 1 := by
    unfold c
    rw [map_mul,map_mul,map_mul,map_inv,map_inv,mul_comm (σ g),mul_assoc (σ d),
      mul_inv_cancel,mul_one,mul_inv_cancel]
  have hh : R g * R d = R c * R d * R g := by
    rw [← map_mul,← map_mul,← map_mul]
    unfold c
    rw [inv_mul_cancel_right,inv_mul_cancel_right]
  change R g * R (d^e) = R (d^e) * R g
  rw [map_pow,central_pow_formula hh (hc.commutes d c h₀),h _ h₀,one_mul]

end Pythagorean.Labels
