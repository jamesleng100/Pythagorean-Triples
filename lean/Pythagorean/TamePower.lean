import Pythagorean.PrimaryReduction
import Pythagorean.CentralPowers
import Pythagorean.Forbid

/-!
# Removing the characteristic from the exponent on the three labels
-/

noncomputable section

namespace Pythagorean.Labels

variable {p e : ℕ} {A H Λ : Type} [AddCommGroup A] [Group H] [CommGroup Λ]
  {σ : H →* Λ} {R : H →* AddAut A} {x z t : A}

theorem strip_prime (hp : p.Prime) (he : 0 < e) :
    ∃ n a : ℕ, ¬ p ∣ n ∧ e = n * p^a := by
  induction e using Nat.strong_induction_on with
  | h e ih =>
    by_cases h : p ∣ e
    · obtain ⟨d,hd⟩ := h
      have hd' : 0 < d := Nat.pos_of_ne_zero (by intro h₀; simp [h₀,hd] at he)
      obtain ⟨n,a,hn,ha⟩ := ih d (by
        rw [hd]
        simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt hd') hd'
      exact ⟨n,a+1,hn,by rw [hd,ha,pow_succ]; ac_rfl⟩
    · exact ⟨e,0,h,by simp⟩

theorem CentralKernel.tame (hc : CentralKernel σ R) (hp : p.Prime)
    (hx : FixedPrimary σ R p x) (hz : FixedPrimary σ R p z) (ht : FixedPrimary σ R p t)
    (c : H) (he : σ c = 1) :
    ∃ n : ℕ, (n:ZMod p) ≠ 0 ∧ Fixes (R (c^n)) x z t := by
  obtain ⟨e,he',hh⟩ := hc.exponent
  obtain ⟨n,a,hn,ha⟩ := strip_prime hp he'
  have h₀ : σ (c^n) = 1 := by rw [map_pow,he,one_pow]
  have h₁ : R (c^n) ^ (p^a) = 1 := by rw [map_pow,← pow_mul,← ha,hh c he]
  exact ⟨n,fun h => hn ((ZMod.natCast_eq_zero_iff n p).mp h),
    hx _ h₀ _ h₁,hz _ h₀ _ h₁,ht _ h₀ _ h₁⟩

def autKilled (p : ℕ) (A : Type) [AddCommGroup A] :
    AddAut A →* AddAut (killed p A) where
  toFun f := {
    toFun := restrictKilled p f
    invFun := restrictKilled p f.symm
    left_inv v := Subtype.ext (f.symm_apply_apply v.val)
    right_inv v := Subtype.ext (f.apply_symm_apply v.val)
    map_add' := map_add _
  }
  map_one' := by apply AddEquiv.ext; intro v; exact Subtype.ext rfl
  map_mul' f g := by apply AddEquiv.ext; intro v; exact Subtype.ext rfl

end Pythagorean.Labels
