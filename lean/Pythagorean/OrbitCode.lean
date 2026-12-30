import Pythagorean.Core

/-!
# Encoding the kernel modulo the core on one finite orbit
-/

noncomputable section

namespace Pythagorean.Labels

open Set

variable {A H Λ : Type} [AddCommGroup A] [Group H] [CommGroup Λ]
  {σ : H →* Λ} {R : H →* AddAut A} {x : A}

def orbit (σ : H →* Λ) (R : H →* AddAut A) (x : A) : Set A :=
  {a | ∃ k, σ k = 1 ∧ R k x = a}

theorem SmallKernel.orbit_finite (hk : SmallKernel σ R) (x : A) :
    (orbit σ R x).Finite := by
  obtain ⟨B,hB⟩ := hk x
  apply B.finite_toSet.subset
  rintro a ⟨k,hk,rfl⟩
  exact hB k hk

theorem orbit_self (σ : H →* Λ) (R : H →* AddAut A) (x : A) : x ∈ orbit σ R x :=
  ⟨1,map_one _,by rw [map_one]; rfl⟩

theorem orbit_mem {g : H} (hg : σ g = 1) {v : A} (hv : v ∈ orbit σ R x) :
    R g v ∈ orbit σ R x := by
  obtain ⟨k,hk,rfl⟩ := hv
  exact ⟨g*k,by rw [map_mul,hg,hk,mul_one],by rw [map_mul]; rfl⟩

theorem kernelCore_iff {k : H} : k ∈ kernelCore σ R x ↔
    σ k = 1 ∧ ∀ v ∈ orbit σ R x, R k v = v := by
  constructor
  · intro hk
    refine ⟨(core_sub σ _ hk).1,?_⟩
    rintro v ⟨g,hg,rfl⟩
    have h : k ∈ conjugate g (fixedBy σ R x) := hk g hg
    rw [fixed_transport] at h
    exact h.2
  · rintro ⟨hk,hv⟩ g hg
    change k ∈ conjugate g (fixedBy σ R x)
    rw [fixed_transport]
    exact ⟨hk,hv _ ⟨g,hg,rfl⟩⟩

def code (σ : H →* Λ) (R : H →* AddAut A) (x : A) (k : σ.ker) :
    orbit σ R x → orbit σ R x :=
  fun v => ⟨R k.val v.val,orbit_mem k.2 v.2⟩

theorem code_eq {k d : σ.ker} :
    code σ R x k = code σ R x d ↔ d.val⁻¹*k.val ∈ kernelCore σ R x := by
  have hk : σ k.val = 1 := k.2
  have hd : σ d.val = 1 := d.2
  rw [kernelCore_iff]
  have hi (a : A) : R (d.val⁻¹*k.val) a = a ↔ R k.val a = R d.val a := by
    refine (R d.val).injective.eq_iff.symm.trans ?_
    change ((R d.val * R (d.val⁻¹*k.val)) a = _) ↔ _
    rw [← map_mul,mul_inv_cancel_left]
  constructor
  · intro h
    refine ⟨by simp [hk,hd],fun v hv => (hi v).mpr ?_⟩
    exact congrArg Subtype.val (congrFun h ⟨v,hv⟩)
  · rintro ⟨_,h⟩
    funext v
    exact Subtype.ext ((hi _).mp (h _ v.property))

theorem SmallKernel.finite_reps (hk : SmallKernel σ R) (x : A) :
    ∃ B : Finset H, ∀ k, σ k = 1 → ∃ d ∈ B, σ d = 1 ∧ d⁻¹*k ∈ kernelCore σ R x := by
  classical
  let _ : Finite (orbit σ R x) := (hk.orbit_finite x).to_subtype
  let e := code σ R x
  let f := Function.invFun e
  have hf : (Set.range fun i => (f i).val).Finite := Set.finite_range _
  refine ⟨hf.toFinset,?_⟩
  intro k h₀
  let a : σ.ker := ⟨k,h₀⟩
  refine ⟨(f (e a)).val, hf.mem_toFinset.mpr ⟨_,rfl⟩,(f (e a)).property,?_⟩
  exact (code_eq (k := a) (d := f (e a))).mp (Function.invFun_eq ⟨a,rfl⟩).symm

end Pythagorean.Labels
