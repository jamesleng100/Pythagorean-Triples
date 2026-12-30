import Pythagorean.Stabilizer
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Conjugacy of the kernel cores

A core is a subset of the actual kernel. Its translates depend only
on the quotient value. We do not assume a section of the quotient
is multiplicative.
-/

noncomputable section

namespace Pythagorean.Labels

open Set

variable {A H Λ : Type} [AddCommGroup A] [Group H] [CommGroup Λ]
  {σ : H →* Λ} {R : H →* AddAut A} {x z t : A}

def conjugate (g : H) (X : Set H) : Set H := {k | g⁻¹*k*g ∈ X}

theorem conjugate_mul (g d : H) (X : Set H) :
    conjugate (g*d) X = conjugate g (conjugate d X) := by
  ext k
  simp [conjugate,mul_assoc]

theorem conjugate_one (X : Set H) : conjugate 1 X = X := by
  ext k
  simp [conjugate]

theorem conjugate_inv (g : H) (X : Set H) : conjugate g⁻¹ (conjugate g X) = X := by
  rw [← conjugate_mul,inv_mul_cancel,conjugate_one]

def core (σ : H →* Λ) (S : Set H) : Set H :=
  {k | ∀ d, σ d = 1 → d⁻¹*k*d ∈ S}

theorem core_sub (σ : H →* Λ) (S : Set H) : core σ S ⊆ S := by
  intro k hk
  simpa using hk 1 (map_one σ)

theorem core_fixed {d : H} (hd : σ d = 1) (S : Set H) :
    conjugate d (core σ S) = core σ S := by
  ext k
  constructor
  · intro hk a ha
    have h := hk (d⁻¹*a) (by simp [hd,ha])
    simpa [mul_assoc] using h
  · intro hk a ha
    have h := hk (d*a) (by simp [hd,ha])
    simpa [mul_assoc] using h

theorem core_transport (σ : H →* Λ) (g : H) (S : Set H) :
    conjugate g (core σ S) = core σ (conjugate g S) := by
  ext k
  constructor
  · intro hk d hd
    have h := hk (g⁻¹*d*g) (by simp [hd])
    change g⁻¹ * (d⁻¹*k*d) * g ∈ S
    simpa [mul_assoc] using h
  · intro hk d hd
    have h := hk (g*d*g⁻¹) (by simp [hd])
    change g⁻¹ * ((g*d*g⁻¹)⁻¹*k*(g*d*g⁻¹)) * g ∈ S at h
    simpa [mul_assoc] using h

theorem fixed_transport (σ : H →* Λ) (R : H →* AddAut A) (g : H) (x : A) :
    conjugate g (fixedBy σ R x) = fixedBy σ R (R g x) := by
  ext k
  change (σ (g⁻¹*k*g) = 1 ∧ R (g⁻¹*k*g) x = x) ↔ (σ k = 1 ∧ R k (R g x) = R g x)
  have hs : σ (g⁻¹*k*g) = σ k := by
    rw [map_mul,map_mul,map_inv,mul_comm (σ g)⁻¹, mul_assoc,inv_mul_cancel,mul_one]
  rw [hs]
  apply and_congr_right
  intro _
  refine (R g).injective.eq_iff.symm.trans ?_
  change ((R g * R (g⁻¹*k*g)) x = R g x) ↔ _
  rw [← map_mul, ← mul_assoc,mul_inv_cancel_left,map_mul]
  rfl

abbrev kernelCore (σ : H →* Λ) (R : H →* AddAut A) (x : A) :=
  core σ (fixedBy σ R x)

theorem Aligned.cores {g j : H} (h : Aligned σ R g j x z t) :
    conjugate g (kernelCore σ R x) = kernelCore σ R t ∧
    conjugate j (kernelCore σ R z) = kernelCore σ R t := by
  unfold kernelCore
  rw [core_transport,core_transport,fixed_transport,fixed_transport,h.1,h.2]
  exact ⟨rfl,rfl⟩

def coreStab (X : Set H) : Subgroup H where
  carrier := {g | conjugate g X = X}
  one_mem' := conjugate_one X
  mul_mem' := by
    intro g d hg hd
    change conjugate (g*d) X = X
    rw [conjugate_mul,show conjugate d X = X from hd]
    exact hg
  inv_mem' := by
    intro g hg
    change conjugate g⁻¹ X = X
    calc
      _ = conjugate g⁻¹ (conjugate g X) := congrArg (conjugate g⁻¹) (Eq.symm hg)
      _ = X := conjugate_inv _ _

def stabilizerImage (σ : H →* Λ) (S : Set H) : Subgroup Λ :=
  (coreStab (core σ S)).map σ

theorem stab_iff {g : H} {S : Set H} :
    σ g ∈ stabilizerImage σ S ↔ conjugate g (core σ S) = core σ S := by
  constructor
  · rintro ⟨d,hd,he⟩
    have hg : σ (d⁻¹*g) = 1 := by rw [map_mul,map_inv,he,inv_mul_cancel]
    have h := congrArg (conjugate d) (core_fixed hg S)
    rw [← conjugate_mul,mul_inv_cancel_left] at h
    exact h.trans hd
  · intro hg
    exact ⟨g,hg,rfl⟩

theorem stab_congr {g j : H} {S : Set H}
    (he : conjugate g (core σ S) = conjugate j (core σ S)) :
    σ g⁻¹ * σ j ∈ stabilizerImage σ S := by
  rw [← map_mul,stab_iff,conjugate_mul,← he,conjugate_inv]

end Pythagorean.Labels
