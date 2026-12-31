import Pythagorean.CentralDefect

/-!
# Changing the label module by a homomorphism of automorphism groups
-/

noncomputable section

namespace Pythagorean.Labels

variable {A B H Λ : Type} [AddCommGroup A] [AddCommGroup B] [Group H] [CommGroup Λ]
  {R : H →* AddAut A} {σ : H →* Λ} {m : D → H}

theorem CentralKernel.change (hc : CentralKernel σ R) (φ : AddAut A →* AddAut B) :
    CentralKernel σ (φ.comp R) := by
  classical
  obtain ⟨S,hS⟩ := hc.finite
  exact ⟨⟨S.image φ,fun g h => Finset.mem_image_of_mem _ (hS g h)⟩,
    fun g k hk => (hc.commutes g k hk).map φ⟩

theorem CentralDefect.change (hd : CentralDefect R m) (φ : AddAut A →* AddAut B) :
    CentralDefect (φ.comp R) m := fun q r g => (hd q r g).map φ

end Pythagorean.Labels
