import Pythagorean.CoreModule

/-!
# A representation with finite central kernel image
-/

noncomputable section

namespace Pythagorean.Labels

variable {A H Λ : Type} [AddCommGroup A] [Group H] [CommGroup Λ]
  {σ : H →* Λ} {R : H →* AddAut A} {t : A}

structure CentralKernel (σ : H →* Λ) (R : H →* AddAut A) : Prop where
  finite : ∃ B : Finset (AddAut A), ∀ k, σ k = 1 → R k ∈ B
  commutes : ∀ g k, σ k = 1 → Commute (R g) (R k)

def centralMap (σ : H →* Λ) (R : H →* AddAut A) (t : A) :
    centralLifts σ R t →* Λ :=
  σ.comp (centralLifts σ R t).subtype

def centralRep (σ : H →* Λ) (R : H →* AddAut A) (t : A) :
    centralLifts σ R t →* AddAut (coreGroup σ R t) :=
  (onCore σ R t).comp (Subgroup.inclusion (show centralLifts σ R t ≤
    coreStab (kernelCore σ R t) from fun _ h => h.1))

theorem centralRep_eval (g : centralLifts σ R t) (v : coreGroup σ R t) :
    (centralRep σ R t g v).val = R g.val v.val := rfl

theorem SmallKernel.centralKernel (hk : SmallKernel σ R) (t : A) :
    CentralKernel (centralMap σ R t) (centralRep σ R t) := by
  classical
  constructor
  · obtain ⟨B,hB⟩ := hk.finite_reps t
    let f := fun d : H => if h : σ d = 1 then onCore σ R t ⟨d,core_fixed h _⟩ else 1
    refine ⟨B.image f,?_⟩
    intro k hk
    obtain ⟨d,hd,hd',he⟩ := hB k.val hk
    refine Finset.mem_image.mpr ⟨d,hd,?_⟩
    unfold f
    rw [dif_pos hd']
    apply AddEquiv.ext
    intro v
    exact Subtype.ext (same_on_coreGroup v.2 he).symm
  · intro g k hk
    apply AddEquiv.ext
    intro v
    exact Subtype.ext (commutes_on_coreGroup g.2 hk v.2)

theorem CentralKernel.small (hc : CentralKernel σ R) : SmallKernel σ R := by
  classical
  intro v
  obtain ⟨B,hB⟩ := hc.finite
  exact ⟨B.image (fun f => f v),fun k hk => Finset.mem_image_of_mem _ (hB k hk)⟩

theorem CentralKernel.commutators (hc : CentralKernel σ R) (g k j : H) :
    Commute (R g) (R (k*j*k⁻¹*j⁻¹)) :=
  hc.commutes _ _ (by
    rw [map_mul,map_mul,map_mul,map_inv,map_inv,mul_comm (σ k),mul_assoc (σ j),
      mul_inv_cancel,mul_one,mul_inv_cancel])

end Pythagorean.Labels
