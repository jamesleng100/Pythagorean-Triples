import Pythagorean.CommonCore
import Pythagorean.Profiles

/-!
# Choosing one lift per ratio with finitely many right errors
-/

noncomputable section

namespace Pythagorean.Labels

open Set

variable {A H Λ : Type} [AddCommGroup A] [Group H] [CommGroup Λ]
  {σ : H →* Λ} {δ : D → Λ} {R : H →* AddAut A} {x z t : A}

def RightErrors (σ : H →* Λ) (δ : D → Λ) (R : H →* AddAut A) (t : A)
    (l : D → H) (B : Finset H) : Prop :=
  ∀ q, ∃ b ∈ B, b ∈ coreStab (kernelCore σ R t) ∧ δ q = σ (l q * b)

theorem FixesCore.choose (hf : FixesCore σ δ R t) (ho : Function.Surjective σ)
    (hk : SmallKernel σ R) :
    ∃ (l : D → H) (B : Finset H), (∀ q, l q ∈ centralLifts σ R t) ∧ RightErrors σ δ R t l B := by
  obtain ⟨B,hB⟩ := hk.finite_profiles t
  choose j hj using ho
  choose b hb hb' hc using fun q => hB (j (δ q)) (hf q _ (hj _))
  refine ⟨fun q => (b q)⁻¹ * j (δ q),B,hc,fun q => ⟨b q,hb q,hb' q,?_⟩⟩
  rw [map_mul,map_mul,map_inv,hj,mul_comm (σ (b q))⁻¹,mul_assoc,inv_mul_cancel,mul_one]

variable {l : D → H} {B : Finset H}

theorem RightErrors.change (h : RightErrors σ δ R t l B) :
    FiniteChange δ (fun q => σ (l q)) := by
  classical
  refine ⟨B.image σ,?_⟩
  intro q
  obtain ⟨b,hb,_,he⟩ := h q
  exact ⟨σ b,Finset.mem_image_of_mem _ hb,by rw [he,map_mul,mul_comm]⟩

theorem same_action {g j : H} (h : j⁻¹*g ∈ kernelCore σ R x) :
    R g x = R j x := by
  have hh := (core_sub σ _ h).2
  have he := congrArg (R j) hh
  change (R j * R (j⁻¹*g)) x = _ at he
  rwa [← map_mul,mul_inv_cancel_left] at he

theorem RightErrors.represent (h : RightErrors σ δ R t l B) (hk : SmallKernel σ R) :
    ∃ C : Finset H, ∀ q g, σ g = δ q → ∃ d ∈ C,
      d ∈ coreStab (kernelCore σ R t) ∧
      ∀ v, kernelCore σ R v = kernelCore σ R t → R g v = R (l q) (R d v) := by
  classical
  obtain ⟨F,hF⟩ := hk.finite_reps t
  refine ⟨(B ×ˢ F).image (fun e => e.1*e.2),?_⟩
  intro q g hg
  obtain ⟨b,hb,hb',he⟩ := h q
  let k := (l q*b)⁻¹ * g
  have h₀ : σ k = 1 := by unfold k; rw [map_mul,map_inv,hg,he,inv_mul_cancel]
  obtain ⟨a,ha,ha',hc⟩ := hF _ h₀
  have ha₀ : a ∈ coreStab (kernelCore σ R t) := core_fixed ha' _
  refine ⟨b*a,Finset.mem_image.mpr ⟨(b,a),Finset.mem_product.mpr ⟨hb,ha⟩,rfl⟩,
    Subgroup.mul_mem _ hb' ha₀,?_⟩
  intro v hv
  have h' : a⁻¹*k ∈ kernelCore σ R v := by rw [hv]; exact hc
  have e : g = l q * b * k := (mul_inv_cancel_left _ _).symm
  calc
    R g v = R (l q*b*k) v := congrArg (fun d => R d v) e
    _ = R (l q*b) (R k v) := by rw [map_mul]; rfl
    _ = R (l q) (R (b*a) v) := by rw [same_action h',map_mul,map_mul]; rfl

end Pythagorean.Labels
