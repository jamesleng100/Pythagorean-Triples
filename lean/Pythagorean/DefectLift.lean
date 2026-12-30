import Pythagorean.CentralAction
import Pythagorean.FiniteChange

/-!
# Finite defect for actual operators

A quotient of the group of lifts need not be onto the larger ambient
abelian group. Only nonempty fibres of a finite defect set are used.
-/

noncomputable section

namespace Pythagorean.Labels

variable {A H Λ J : Type} [AddCommGroup A] [Group H] [CommGroup Λ] [Group J]
  {σ : H →* Λ} {R : H →* AddAut A} {l : D → H}

theorem CentralKernel.fibres (hk : CentralKernel σ R) (B : Finset Λ) :
    ∃ C : Finset (AddAut A), ∀ g, σ g ∈ B → R g ∈ C := by
  classical
  obtain ⟨K,hK⟩ := hk.finite
  let j := Function.invFun σ
  refine ⟨(B ×ˢ K).image (fun p => R (j p.1) * p.2),?_⟩
  intro g hg
  have he : σ (j (σ g)) = σ g := Function.invFun_eq ⟨g,rfl⟩
  have h₀ : σ ((j (σ g))⁻¹*g) = 1 := by rw [map_mul,map_inv,he,inv_mul_cancel]
  exact Finset.mem_image.mpr ⟨(σ g,R ((j (σ g))⁻¹*g)),Finset.mem_product.mpr ⟨hg,hK _ h₀⟩,by
    change R (j (σ g)) * R ((j (σ g))⁻¹*g) = _
    rw [← map_mul,mul_inv_cancel_left]⟩

theorem CentralKernel.defect (hk : CentralKernel σ R)
    (hd : FiniteDefect (fun q => σ (l q))) : FiniteDefect (fun q => R (l q)) := by
  obtain ⟨B,hB⟩ := hd
  obtain ⟨C,hC⟩ := hk.fibres B
  refine ⟨C,?_⟩
  intro q r
  obtain ⟨d,hd,he⟩ := hB q r
  dsimp only at he
  let k := (l q * l r)⁻¹ * l (q*r)
  have h₀ : σ k = d := by
    unfold k
    rw [map_mul,map_inv,map_mul,he,inv_mul_cancel_left]
  refine ⟨R k,hC _ (h₀.symm ▸ hd),?_⟩
  rw [← map_mul,← map_mul]
  exact congrArg R (mul_inv_cancel_left _ _).symm

theorem defect_comp {m : D → H} (hd : FiniteDefect m) (φ : H →* J) :
    FiniteDefect (fun q => φ (m q)) := by
  classical
  obtain ⟨B,hB⟩ := hd
  refine ⟨B.image φ,?_⟩
  intro q r
  obtain ⟨e,he,heq⟩ := hB q r
  exact ⟨φ e,Finset.mem_image_of_mem _ he,by simp only [heq,map_mul]⟩

theorem FiniteDefect.right_change {m : D → H} (B : Finset H)
    (hf : ∀ q, ∃ b ∈ B, l q = m q * b)
    (hd : FiniteDefect (fun q => σ (l q))) : FiniteDefect (fun q => σ (m q)) := by
  classical
  apply FiniteChange.defect _ hd
  refine ⟨B.image σ,?_⟩
  intro q
  obtain ⟨b,hb,h⟩ := hf q
  exact ⟨σ b,Finset.mem_image_of_mem _ hb,by simp only [h,map_mul,mul_comm]⟩

end Pythagorean.Labels
