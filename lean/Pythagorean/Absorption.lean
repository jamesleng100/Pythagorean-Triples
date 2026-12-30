import Pythagorean.FiniteChange
import Pythagorean.Atoms

/-!
# Absorbing the errors into the first two labels

The labels are changed by two fixed elements of the group. Both new
kernel cores and the third core can be taken equal and fixed by every
lift of the corrected image.
-/

noncomputable section

namespace Pythagorean.Labels

open Set Filter

variable {A H Λ ι : Type} [AddCommGroup A] [Group H] [CommGroup Λ]
  {σ : H →* Λ} {γ δ : D → Λ} {R : H →* AddAut A} {L : Finset H}
  {u : ι → Weights} {P : Ultrafilter ι} {x z t : A}

theorem cancel_right_action (R : H →* AddAut A) (g a : H) (x : A) :
    R (g*a⁻¹) (R a x) = R g x := by
  change (R (g*a⁻¹) * R a) x = _
  rw [← map_mul,inv_mul_cancel_right]

theorem Surviving.absorb (hs : Surviving σ γ R u P L x z t)
    (he : Escape σ γ R u P) (hk : SmallKernel σ R) (hf : FiniteChange γ δ) :
    ∃ a b : H, ¬ Rare u P (alignedRelation σ δ R {1} (R a x) (R b z) t) := by
  classical
  obtain ⟨B,hB⟩ := hf.errors he.onto L
  let E := fun a b : H => alignedRelation σ δ R {1} (R a x) (R b z) t
  by_contra! hn
  have hr : Rare u P (⋃ a ∈ B, ⋃ b ∈ B, E a b) :=
    Rare.finiteUnion fun a _ => Rare.finiteUnion fun b _ => hn a b
  apply hs.aligned he hk
  apply hr.mono
  rintro p ⟨g,j,hg,hj,heq,ha⟩
  obtain ⟨a,ha',h₁⟩ := hB _ _ hg
  obtain ⟨b,hb',h₂⟩ := hB _ _ hj
  refine mem_iUnion₂.mpr ⟨a,ha',mem_iUnion₂.mpr ⟨b,hb',g*a⁻¹,j*b⁻¹,
    ⟨1,by simp,by rw [map_one,one_mul,h₁]⟩,⟨1,by simp,by rw [map_one,one_mul,h₂]⟩,?_⟩⟩
  unfold Aligned
  rw [cancel_right_action,cancel_right_action]
  exact ⟨heq,ha⟩

theorem conjugate_eq_of_eq {g j : H} (h : σ g = σ j) (S : Set H) :
    conjugate g (core σ S) = conjugate j (core σ S) := by
  have hc := congrArg (conjugate j) (core_fixed (σ := σ) (d := j⁻¹*g)
    (by rw [map_mul,map_inv,h,inv_mul_cancel]) S)
  rwa [← conjugate_mul,mul_inv_cancel_left] at hc

theorem conjugate_comm (σ : H →* Λ) (g j : H) (S : Set H) :
    conjugate g (conjugate j (core σ S)) = conjugate j (conjugate g (core σ S)) := by
  rw [← conjugate_mul,← conjugate_mul]
  exact conjugate_eq_of_eq (by rw [map_mul,map_mul,mul_comm]) _

def FixesCore (σ : H →* Λ) (δ : D → Λ) (R : H →* AddAut A) (x : A) : Prop :=
  ∀ q g, σ g = δ q → conjugate g (kernelCore σ R x) = kernelCore σ R x

theorem FixesCore.translated (h : FixesCore σ δ R x) (a : H) :
    FixesCore σ δ R (R a x) := by
  intro q g hg
  have hx : kernelCore σ R (R a x) = conjugate a (kernelCore σ R x) := by
    rw [kernelCore,kernelCore,core_transport,fixed_transport]
  rw [hx,conjugate_comm σ g a,h q g hg]

theorem Surviving.correct [Countable Λ] (hs : Surviving σ γ R u P L x z t)
    (he : Escape σ γ R u P) (hk : SmallKernel σ R) (ha : AtomProblem u P) :
    ∃ δ : D → Λ, FiniteChange γ δ ∧ FixesCore σ δ R x := by
  classical
  let J := stabilizerImage σ (fixedBy σ R x)
  let π := QuotientGroup.mk' J
  choose j hj using QuotientGroup.mk'_surjective J
  obtain ⟨C,hC⟩ := hs.core_finite he hk ha
  let δ := fun q => (j (π (γ q)))⁻¹ * γ q
  refine ⟨δ, ⟨C.image j,fun q => ⟨_,Finset.mem_image_of_mem j (hC q),?_⟩⟩,?_⟩
  · exact (mul_inv_cancel_left _ _).symm
  · intro q g hg
    apply stab_iff.mp
    apply (QuotientGroup.eq_one_iff _).mp
    change π (σ g) = 1
    rw [hg]
    unfold δ
    have h' : π (j (π (γ q))) = π (γ q) := hj _
    rw [map_mul,map_inv,h',inv_mul_cancel]

end Pythagorean.Labels
