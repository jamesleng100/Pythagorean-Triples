import Pythagorean.OrbitCode

/-!
# Killing the conjugation action by finite corrections

A kernel class is encoded by its action on a finite orbit. Conjugating
one representative of each class gives finitely many possibilities.
-/

noncomputable section

namespace Pythagorean.Labels

variable {A H Λ : Type} [AddCommGroup A] [Group H] [CommGroup Λ]
  {σ : H →* Λ} {R : H →* AddAut A} {t : A} {g d : H}

def conjKer (g : H) (k : σ.ker) : σ.ker :=
  ⟨g*k.val*g⁻¹,by
    change σ (g*k.val*g⁻¹) = 1
    rw [map_mul,map_mul,map_inv,show σ k.val = 1 from k.2,mul_one,mul_inv_cancel]⟩

theorem conjKer_mul (g d : H) (k : σ.ker) :
    conjKer (g*d) k = conjKer g (conjKer d k) := by
  apply Subtype.ext
  simp [conjKer,mul_assoc]

theorem conjKer_one (k : σ.ker) : conjKer 1 k = k := by
  apply Subtype.ext
  simp [conjKer]

theorem code_conj (hg : g ∈ coreStab (kernelCore σ R t)) {k j : σ.ker}
    (h : code σ R t k = code σ R t j) :
    code σ R t (conjKer g k) = code σ R t (conjKer g j) := by
  apply code_eq.mpr
  change (g*j.val*g⁻¹)⁻¹ * (g*k.val*g⁻¹) ∈ kernelCore σ R t
  have he : conjugate g (kernelCore σ R t) = kernelCore σ R t := hg
  rw [← he]
  change g⁻¹ * ((g*j.val*g⁻¹)⁻¹ * (g*k.val*g⁻¹)) * g ∈ kernelCore σ R t
  simpa [mul_assoc] using (code_eq.mp h)

def centralLifts (σ : H →* Λ) (R : H →* AddAut A) (t : A) : Subgroup H where
  carrier := {g | g ∈ coreStab (kernelCore σ R t) ∧
    ∀ k : σ.ker, code σ R t (conjKer g k) = code σ R t k}
  one_mem' := ⟨Subgroup.one_mem _,fun k => by rw [conjKer_one]⟩
  mul_mem' := by
    rintro g j ⟨hg,h₁⟩ ⟨hj,h₂⟩
    exact ⟨Subgroup.mul_mem _ hg hj,fun k => by rw [conjKer_mul,h₁,h₂]⟩
  inv_mem' := by
    rintro g ⟨hg,h⟩
    refine ⟨Subgroup.inv_mem _ hg,fun k => ?_⟩
    have h' := h (conjKer g⁻¹ k)
    rw [← conjKer_mul,mul_inv_cancel,conjKer_one] at h'
    exact h'.symm

abbrev CodeSpace (σ : H →* Λ) (R : H →* AddAut A) (t : A) :=
  orbit σ R t → orbit σ R t

def profile (σ : H →* Λ) (R : H →* AddAut A) (t : A) (g : H) :
    CodeSpace σ R t → CodeSpace σ R t :=
  fun f => code σ R t (conjKer g (Function.invFun (code σ R t) f))

theorem profile_eq (hg : g ∈ coreStab (kernelCore σ R t)) (k : σ.ker) :
    profile σ R t g (code σ R t k) = code σ R t (conjKer g k) :=
  code_conj hg (Function.invFun_eq ⟨k,rfl⟩)

theorem central_of_profile_eq (hg : g ∈ coreStab (kernelCore σ R t))
    (hd : d ∈ coreStab (kernelCore σ R t)) (h : profile σ R t g = profile σ R t d) :
    d⁻¹*g ∈ centralLifts σ R t := by
  refine ⟨Subgroup.mul_mem _ (Subgroup.inv_mem _ hd) hg,?_⟩
  intro k
  have hh := congrFun h (code σ R t k)
  rw [profile_eq hg,profile_eq hd] at hh
  have he := code_conj (Subgroup.inv_mem _ hd) hh
  rwa [← conjKer_mul, ← conjKer_mul,inv_mul_cancel,conjKer_one] at he

theorem SmallKernel.finite_profiles (hk : SmallKernel σ R) (t : A) :
    ∃ B : Finset H, ∀ g ∈ coreStab (kernelCore σ R t), ∃ d ∈ B,
      d ∈ coreStab (kernelCore σ R t) ∧ d⁻¹*g ∈ centralLifts σ R t := by
  classical
  let _ : Finite (orbit σ R t) := (hk.orbit_finite t).to_subtype
  let f := fun g : coreStab (kernelCore σ R t) => profile σ R t g.val
  let j := Function.invFun f
  have hf : (Set.range fun i => (j i).val).Finite := Set.finite_range _
  refine ⟨hf.toFinset,?_⟩
  intro g hg
  let a : coreStab (kernelCore σ R t) := ⟨g,hg⟩
  refine ⟨(j (f a)).val,hf.mem_toFinset.mpr ⟨_,rfl⟩,(j (f a)).property,?_⟩
  have he : f (j (f a)) = f a := Function.invFun_eq ⟨a,rfl⟩
  exact central_of_profile_eq hg (j (f a)).property he.symm

end Pythagorean.Labels
