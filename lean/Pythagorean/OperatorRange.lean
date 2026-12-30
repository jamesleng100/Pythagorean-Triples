import Pythagorean.OperatorInput
import Pythagorean.OrbitDescent

/-!
# Transporting an orbit bound back from the commuting part
-/

noncomputable section

namespace Pythagorean.Labels

open Set

variable {A H Λ : Type} [AddCommGroup A] [Group H] [CommGroup Λ]
  {σ : H →* Λ} {R : H →* AddAut A} {l m : D → H}
  {z : A} {b : H}

def applyQ (f : AddAut A) : SpanQ A →ₗ[ℚ] SpanQ A :=
  let j : A →ₗ[ℤ] A := {
    toFun := f
    map_add' := map_add f
    map_smul' := fun n v => map_zsmul f n v
  }
  j.baseChange ℚ

theorem applyQ_embed (f : AddAut A) (v : A) :
    applyQ f (embedQ A v) = embedQ A (f v) := rfl

theorem CentralKernel.right_div (hk : CentralKernel σ R) (ha : Adjusts l m) (b : H) :
    ∃ C : Finset (AddAut A), ∀ q, R (l q * (m q*b)⁻¹) ∈ C := by
  classical
  obtain ⟨B,hB⟩ := ha
  obtain ⟨C,hC⟩ := hk.fibres (B.image (fun d => σ d * (σ b)⁻¹))
  refine ⟨C,fun q => hC _ ?_⟩
  obtain ⟨d,hd,h⟩ := hB q
  refine Finset.mem_image.mpr ⟨d,hd,?_⟩
  change σ d * (σ b)⁻¹ = _
  rw [h,map_mul,map_inv,map_mul,map_mul,mul_inv_rev]
  calc
    _ = σ d * (σ b)⁻¹ * (σ (m q) * (σ (m q))⁻¹) := by rw [mul_inv_cancel,mul_one]
    _ = _ := by ac_rfl

theorem Adjusts.finite (ha : Adjusts l m) (hk : CentralKernel σ R)
    (hf : (normalizedRange R m (R b z)).Finite) : (normalizedRange R l z).Finite := by
  obtain ⟨C,hC⟩ := hk.right_div ha b
  apply ((C.finite_toSet.prod hf).image (fun p => applyQ p.1 p.2)).subset
  rintro _ ⟨q,rfl⟩
  refine ⟨(_, _), ⟨hC q,⟨q,rfl⟩⟩,?_⟩
  change applyQ (R (l q * (m q*b)⁻¹))
    ((q.val^2)⁻¹ • embedQ A (R (m q) (R b z))) = _
  rw [map_smul,applyQ_embed]
  change (q.val^2)⁻¹ • embedQ A ((R (l q * (m q*b)⁻¹) * (R (m q)*R b)) z) = _
  rw [← map_mul R (m q),← map_mul,inv_mul_cancel_right]

theorem CentralKernel.range_finite (hk : CentralKernel σ R) (ha : Adjusts l m)
    {hb : R b z ∈ commutingPart R m}
    (hf : (operatorRange (fun q => hk.restrict m (m q)) ⟨R b z,hb⟩).Finite) :
    (normalizedRange R l z).Finite := by
  apply ha.finite (b := b) hk
  apply (hf.image (subQ (commutingPart R m))).subset
  rintro _ ⟨q,rfl⟩
  refine ⟨_,⟨q,rfl⟩,?_⟩
  rw [map_smul,subQ_embed]
  rfl

end Pythagorean.Labels
