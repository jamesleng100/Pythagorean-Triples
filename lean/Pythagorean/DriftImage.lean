import Pythagorean.DriftChain

/-!
# The values of a distinguished form on a horizontal slice
-/

noncomputable section

namespace Pythagorean.Drift

open Gaussian Finset

def valAt (a : Lattice) (t x : ℤ) := (dot a (x,t)).toNat

def Consecutive (Q : ℕ) (s : Finset ℕ) :=
  ∀ u ∈ s, ∀ v ∈ s, ∀ w, u ≤ w → w ≤ v → u % Q = w % Q → w ∈ s

variable {a : Lattice} {H : ℕ} {t x y z : ℤ} {s : Finset ℤ}

theorem line_injective (ha : a.1 ≠ 0) (hp : ∀ x ∈ s, 0 < dot a (x,t)) :
    Set.InjOn (valAt a t) (↑s : Set ℤ) := by
  intro x hx y hy he
  have hh : dot a (x,t) = dot a (y,t) := by
    have h₁ := hp x hx
    have h₂ := hp y hy
    unfold valAt at he
    omega
  simp only [dot,add_left_inj] at hh
  exact mul_left_cancel₀ ha hh

theorem line_reflect (ha : a.1 ≠ 0) (h₁ : dot a (x,t) ≤ dot a (y,t))
    (h₂ : dot a (y,t) ≤ dot a (z,t)) : Mid x y z := by
  simp only [dot,add_le_add_iff_right] at h₁ h₂
  rcases lt_or_gt_of_ne ha with h|h
  · exact Or.inr ⟨le_of_not_gt fun h' => h₂.not_gt (mul_lt_mul_of_neg_left h' h),
      le_of_not_gt fun h' => h₁.not_gt (mul_lt_mul_of_neg_left h' h)⟩
  exact Or.inl ⟨le_of_mul_le_mul_left h₁ h,le_of_mul_le_mul_left h₂ h⟩

theorem reach (a : Lattice) (x t : ℤ) (H : ℕ) (w : ℤ)
    (hd : ((a.1.natAbs*H:ℕ):ℤ) ∣ w - dot a (x,t)) :
    ∃ y : ℤ, dot a (y,t) = w ∧ (x:ZMod H) = (y:ZMod H) := by
  have hu : a.1 ∣ (a.1.natAbs:ℤ) := by
    rw [Int.natCast_natAbs]
    rcases le_total 0 a.1 with h|h
    · rw [abs_of_nonneg h]
    rw [abs_of_nonpos h]
    exact dvd_neg.mpr (dvd_refl _)
  rw [Nat.cast_mul] at hd
  obtain ⟨k,hk⟩ := (mul_dvd_mul hu (dvd_refl (H:ℤ))).trans hd
  refine ⟨x+H*k,?_,?_⟩
  · simp only [dot] at hk ⊢
    linear_combination -hk
  simp

theorem image_consecutive (ha : a.1 ≠ 0) (hp : ∀ x ∈ s, 0 < dot a (x,t))
    (hs : Chain H (fun x => x ∈ s)) :
    Consecutive (a.1.natAbs*H) (s.image (valAt a t)) := by
  intro u hu v hv w h₁ h₂ he
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hv
  have h₃ := hp x hx
  have h₄ := hp z hz
  have hc := (ZMod.natCast_eq_natCast_iff' _ _ _).mpr he
  rw [← Int.cast_natCast w,← Int.cast_natCast (valAt a t x),ZMod.intCast_eq_intCast_iff_dvd_sub,
    valAt,Int.toNat_of_nonneg h₃.le] at hc
  obtain ⟨y,hy,he'⟩ := reach _ _ _ _ _ hc
  unfold valAt at h₁ h₂
  refine mem_image.mpr ⟨y,hs _ _ _ hx hz (line_reflect (t := t) ha ?_ ?_) he',?_⟩
  · omega
  · omega
  rw [valAt,hy,Int.toNat_natCast]

end Pythagorean.Drift

