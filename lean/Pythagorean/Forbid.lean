import Pythagorean.FiniteTests
import Pythagorean.OperatorInput

/-!
# Removing the finitely many bad commutator actions
-/

noncomputable section

namespace Pythagorean.Labels

open Set

variable {H Λ G A : Type} [Group H] [CommGroup Λ] [Group G] [AddCommGroup A]
  {σ : H →* Λ} {R : H →* AddAut A} {m : D → H} {x z t : A}

def Forbid (ρ : H →* G) (m : D → H) (c : H) : Prop :=
  FiniteTest (fun q r => ∀ g : H, ρ (swapError (m q * (m r)⁻¹) g) ≠ ρ c)

theorem Forbid.transfer {G' : Type} [Group G'] {ρ : H →* G} {ρ' : H →* G'} {c : H}
    (h : Forbid ρ m c) (he : ∀ a b, ρ' a = ρ' b → ρ a = ρ b) : Forbid ρ' m c :=
  FiniteTest.mono h fun _ _ hh g e => hh g (he _ _ e)

def Fixes (b : AddAut A) (x z t : A) : Prop := b x = x ∧ b z = z ∧ b t = t

theorem Forbid.patch (hc : CentralKernel σ R)
    (h : ∀ c : H, σ c = 1 → ¬ Fixes (R c) x z t → Forbid R m c) : Patch R m x z t := by
  classical
  obtain ⟨B,hB⟩ := hc.finite
  let A₀ := fun b : AddAut A => fun q r => ∀ g,
    R (swapError (m q * (m r)⁻¹) g) = b → Fixes b x z t
  have hh (b) : FiniteTest (A₀ b) := by
    by_cases hb : Fixes b x z t
    · exact FiniteTest.trivial fun _ _ _ _ => hb
    by_cases he : ∃ c, σ c = 1 ∧ R c = b
    · obtain ⟨c,hc',rfl⟩ := he
      exact FiniteTest.mono (h c hc' hb) fun _ _ hn g e => (hn g e).elim
    · exact FiniteTest.trivial fun _ _ _ e => (he ⟨_, swapError_kernel σ _ _,e⟩).elim
  obtain ⟨j,hj,he⟩ := (FiniteTest.all B A₀ (fun b _ => hh b)).select
  let l := fun q => m q * (m (j q))⁻¹
  have ha : Adjusts m l := by
    have hf := hj.image m
    exact ⟨hf.toFinset,fun q => ⟨m (j q),hf.mem_toFinset.mpr ⟨_,⟨q,rfl⟩,rfl⟩,
      (inv_mul_cancel_right _ _).symm⟩⟩
  have hf (q r) : Fixes (R (swapError (l q) (l r))) x z t :=
    he q _ (hB _ (swapError_kernel σ _ _)) (l r) rfl
  refine ⟨l,ha,?_,?_,?_⟩
  · rintro _ ⟨⟨q,r⟩,rfl⟩
    exact (hf q r).1
  · rintro _ ⟨⟨q,r⟩,rfl⟩
    exact (hf q r).2.1
  · rintro _ ⟨⟨q,r⟩,rfl⟩
    exact (hf q r).2.2

end Pythagorean.Labels
