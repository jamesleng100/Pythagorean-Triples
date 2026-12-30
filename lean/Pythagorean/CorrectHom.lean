import Pythagorean.RationalLift
import Pythagorean.FiniteChange
import Pythagorean.DefectRange
import Pythagorean.Exponent
import Pythagorean.CentralPowers

/-!
# Correcting a map of finite defect in a bounded-exponent quotient
-/

noncomputable section

namespace Pythagorean.Labels

open Set Recovery

variable {A H Λ Γ : Type} [AddCommGroup A] [Group H] [CommGroup Λ] [CommGroup Γ]
  {R : H →* AddAut A} {σ : H →* Λ} {γ : D → Γ}

theorem FiniteDefect.correct (h : FiniteDefect γ) (he : BoundedExponent Γ) :
    ∃ f : D →* Γ, FiniteChange γ f := by
  classical
  obtain ⟨B,hB⟩ := h
  let J := Subgroup.closure (B : Set Γ)
  let π := QuotientGroup.mk' J
  have hm (q r : D) : π (γ (q*r)) = π (γ q) * π (γ r) := by
    obtain ⟨e,he,hh⟩ := hB q r
    have h₀ : π e = 1 := (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_closure he)
    rw [hh,map_mul,map_mul,h₀,mul_one]
  have ho : π (γ 1) = 1 := by
    apply mul_left_cancel (a := π (γ 1))
    rw [← hm,one_mul,mul_one]
  let φ : D →* (Γ ⧸ J) := { toFun := fun q => π (γ q), map_one' := ho, map_mul' := hm }
  obtain ⟨f,hf⟩ := lift_rationals π (QuotientGroup.mk'_surjective J) φ
  have hJ : (J : Set Γ).Finite := he.finite B
  refine ⟨f,hJ.toFinset,?_⟩
  intro q
  refine ⟨γ q / f q,hJ.mem_toFinset.mpr ?_,(div_mul_cancel _ _).symm⟩
  apply (QuotientGroup.eq_one_iff _).mp
  change π (γ q / f q) = 1
  rw [map_div,hf]
  exact div_self' (π (γ q))

theorem FiniteDefect.factor {l : D → H} (h : FiniteDefect (fun q => σ (l q)))
    (π : H →* Γ) (hπ : ∀ k, σ k = 1 → π k = 1) : FiniteDefect (fun q => π (l q)) := by
  apply h.transfer
  intro p j he
  have ht (φ : H →* Γ) (r : D × D) :
      errorValue (fun q => φ (l q)) r = φ (errorValue l r) := by
    simp [errorValue]
  have hh : σ (errorValue l p) = σ (errorValue l j) := by
    simpa only [errorValue,map_mul,map_inv] using he
  rw [ht,ht]
  apply inv_mul_eq_one.mp
  rw [← map_inv,← map_mul]
  exact hπ _ (by rw [map_mul,map_inv,hh,inv_mul_cancel])

/-- The subgroup of e-th powers in the actual quotient image. -/
def powers (σ : H →* Λ) (e : ℕ) : Subgroup σ.range :=
  (show σ.range →* σ.range from {
    toFun := fun a => a^e
    map_one' := one_pow _
    map_mul' := fun _ _ => mul_pow _ _ _
  }).range

def quotientMap (σ : H →* Λ) (e : ℕ) : H →* (σ.range ⧸ powers σ e) :=
  (QuotientGroup.mk' (powers σ e)).comp σ.rangeRestrict

theorem quotientMap_onto (σ : H →* Λ) (e : ℕ) : Function.Surjective (quotientMap σ e) := by
  intro y
  obtain ⟨⟨a,g,rfl⟩,hy⟩ := QuotientGroup.mk'_surjective (powers σ e) y
  exact ⟨g,hy⟩

theorem quotientMap_bounded (σ : H →* Λ) {e : ℕ} (he : 0 < e) :
    BoundedExponent (σ.range ⧸ powers σ e) := by
  refine ⟨e,he,?_⟩
  intro y
  obtain ⟨a,rfl⟩ := QuotientGroup.mk'_surjective (powers σ e) y
  rw [← map_pow]
  exact (QuotientGroup.eq_one_iff _).mpr ⟨a,rfl⟩

theorem quotientMap_factor (σ : H →* Λ) (e : ℕ) (g : H) (hg : σ g = 1) :
    quotientMap σ e g = 1 := by
  have hh : σ.rangeRestrict g = 1 := Subtype.ext hg
  rw [quotientMap,MonoidHom.comp_apply,hh,map_one]

theorem CentralKernel.quotient_central (hc : CentralKernel σ R)
    {e : ℕ} (he : ∀ d g, Commute (R g) (R (d^e))) {k : H}
    (hk : quotientMap σ e k = 1) (g : H) : Commute (R g) (R k) := by
  have hh : σ.rangeRestrict k ∈ Labels.powers σ e :=
    (QuotientGroup.eq_one_iff (N := Labels.powers σ e) (σ.rangeRestrict k)).mp hk
  obtain ⟨⟨a,d,rfl⟩,hd⟩ := hh
  have h₀ : σ (d^e) = σ k := by
    rw [map_pow]
    exact congrArg Subtype.val hd
  have h₁ := hc.commutes g ((d^e)⁻¹*k) (by rw [map_mul,map_inv,h₀,inv_mul_cancel])
  have h₂ := (he d g).mul_right h₁
  rwa [← map_mul,mul_inv_cancel_left] at h₂

end Pythagorean.Labels
