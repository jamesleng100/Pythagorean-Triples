import Pythagorean.CorrectHom
import Pythagorean.OperatorInput

/-!
# Choosing lifts whose multiplicative errors are central
-/

noncomputable section

namespace Pythagorean.Labels

variable {A H Λ ι : Type} [AddCommGroup A] [Group H] [CommGroup Λ]
  {σ : H →* Λ} {R : H →* AddAut A} {l m j : D → H}
  {u : ι → Weights} {P : Ultrafilter ι}

def CentralDefect (R : H →* AddAut A) (m : D → H) : Prop :=
  ∀ q r g, Commute (R g) (R (errorValue m (q,r)))

theorem Adjusts.trans (h : Adjusts l m) (h' : Adjusts m j) : Adjusts l j := by
  classical
  obtain ⟨B,hB⟩ := h
  obtain ⟨C,hC⟩ := h'
  refine ⟨(C ×ˢ B).image (fun p => p.1*p.2),?_⟩
  intro q
  obtain ⟨b,hb,h₁⟩ := hB q
  obtain ⟨c,hc,h₂⟩ := hC q
  exact ⟨c*b,Finset.mem_image.mpr ⟨(c,b),Finset.mem_product.mpr ⟨hc,hb⟩,rfl⟩,by
    rw [h₁,h₂,mul_assoc]⟩

theorem CentralSystem.central_defect (h : CentralSystem σ R l u P) :
    ∃ m, Adjusts l m ∧ CentralDefect R m := by
  obtain ⟨e,he,hc⟩ := h.kernel.powers
  let π := quotientMap σ e
  have hd := h.defect.factor π (quotientMap_factor σ e)
  obtain ⟨f,hf⟩ := hd.correct (quotientMap_bounded σ he)
  obtain ⟨B,hB⟩ := hf.lift (quotientMap_onto σ e)
  choose b hb heq using hB
  let m := fun q => l q * (b q)⁻¹
  have hm (q) : π (m q) = f q := by
    have hh : π (l q) = π (b q) * f q := heq q
    unfold m
    rw [map_mul,map_inv,hh,mul_comm (π (b q)),mul_assoc,mul_inv_cancel,mul_one]
  refine ⟨m,⟨B,fun q => ⟨b q,hb q,(inv_mul_cancel_right _ _).symm⟩⟩,?_⟩
  intro q r g
  refine h.kernel.quotient_central hc ?_ g
  change π ((m q * m r)⁻¹ * m (q*r)) = 1
  rw [map_mul,map_inv,map_mul,hm,hm,hm,map_mul,inv_mul_cancel]

theorem Adjusts.congr_quotient {G : Type} [Group G] (π : H →* G) [Finite G] (m : D → H) :
    ∃ j, Adjusts m j ∧ ∀ q, π (j q) = 1 := by
  classical
  let f := Function.invFun π
  have hf := Set.finite_range f
  let j := fun q => m q * (f (π (m q)))⁻¹
  refine ⟨j,⟨hf.toFinset,fun q => ⟨_,hf.mem_toFinset.mpr ⟨π (m q),rfl⟩,
    (inv_mul_cancel_right _ _).symm⟩⟩,?_⟩
  intro q
  unfold j
  rw [map_mul,map_inv,show π (f (π (m q))) = π (m q) from Function.invFun_eq ⟨_,rfl⟩,
    mul_inv_cancel]

end Pythagorean.Labels
