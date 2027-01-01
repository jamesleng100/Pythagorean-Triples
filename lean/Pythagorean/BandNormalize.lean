import Pythagorean.BandInterior
import Pythagorean.BandAnnulus

/-!
# Scaling a single annulus to start at one
-/

noncomputable section

namespace Pythagorean.Bands

open Gaussian Principal Infinitesimal Finset Filter
open scoped Classical

def Event {p q : ℕ} (t : Turn p) (u : Turn q) (U : D → ℝ) (C : Four → ℝ)
    (τ K : ℝ) (N : ℕ) (z : Lattice) :=
  let v := entry U C (inputs (forms t u) z)
  Interior (forms t u) τ N z ∧ 1 ≤ width v ∧ width v ≤ K ∧
    |contrast (t.slope z) (u.slope z) v| ≤ 2 * tolerance N * K

def OneScale : Prop :=
  ∀ {p q} (t : Turn p) (u : Turn q), p ≠ q →
    ∀ (l : ℕ) (τ K ζ : ℝ), 0 < τ → 1 ≤ K → 0 < ζ →
    ∀ᶠ N : ℕ in atTop, ∀ (U : D → ℝ) (C : Four → ℝ), bounded U l →
      hits (sample (forms t u) N) (Event t u U C τ K N) < ζ * scale N

variable {p q l N : ℕ} {t : Turn p} {u : Turn q} {U : D → ℝ} {C : Four → ℝ}
    {τ K R : ℝ} {z : Lattice}

theorem shrink_bounded (h : bounded U l) (R : ℝ) : bounded (fun x => U x / R) l := by
  obtain ⟨B,hB,hb⟩ := h
  refine ⟨B.image (· / R),card_image_le.trans hB,fun x y => ?_⟩
  exact mem_image.mpr ⟨_,hb x y,by simp only [sub_div]⟩

theorem normalize (hr : 0 < R) (hi : Interior (forms t u) τ N z)
    (hl : R ≤ sizeAt (forms t u) U C z) (hu : sizeAt (forms t u) U C z ≤ K*R)
    (hf : |contrast (t.slope z) (u.slope z) (entry U C (inputs (forms t u) z))| ≤
          2*tolerance N * sizeAt (forms t u) U C z) :
    Event t u (fun x => U x/R) (fun j => C j/R) τ K N z := by
  let v := entry U C (inputs (forms t u) z)
  let w := entry (fun x => U x/R) (fun j => C j/R) (inputs (forms t u) z)
  have he (j) : w j = v j / R := by simp only [w,v,entry,add_div]
  have hw : width w = width v / R := by
    simp only [width,rowSize,he,← sub_div,abs_div,abs_of_pos hr,add_div]
  have hc : contrast (t.slope z) (u.slope z) w = contrast (t.slope z) (u.slope z) v / R := by
    simp only [contrast,evalRow,he]
    ring
  have hm : width v/R ≤ K := (div_le_iff₀ hr).mpr hu
  change Interior _ _ _ _ ∧ 1 ≤ width w ∧ width w ≤ K ∧ |contrast _ _ w| ≤ _
  rw [hw,hc,abs_div,abs_of_pos hr]
  refine ⟨hi,(one_le_div hr).mpr hl,hm,?_⟩
  have ht : 0 ≤ 2*tolerance N := by unfold tolerance; positivity
  refine (div_le_div_of_nonneg_right hf hr.le).trans ?_
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hm ht

theorem rotated_contrast (t : Turn p) (u : Turn q) (U : D → ℝ) (c c' : Bool → ℝ)
    (z : Lattice) :
    let v := entry U (offsets c c') (inputs (forms t u) z)
    contrast (t.slope z) (u.slope z) v =
      evalRow (t.slope z) (t.linearValue U c z false) (t.linearValue U c z true) -
      evalRow (u.slope z) (u.linearValue U c' z false) (u.linearValue U c' z true) ∧
    width v = rowSize (t.linearValue U c z false) (t.linearValue U c z true)
      (u.linearValue U c' z false) (u.linearValue U c' z true) := by
  simp only [contrast,width,rotated_entry,Bool.false_eq_true,if_true,if_false,and_self]

theorem rows_fit {c c' : Bool → ℝ} (h : closeRows t u U c c' N z) :
    let v := entry U (offsets c c') (inputs (forms t u) z)
    0 < width v ∧ |contrast (t.slope z) (u.slope z) v| ≤ 2*tolerance N * width v := by
  have hh := h.2.2
  obtain ⟨he,hw⟩ := rotated_contrast t u U c c' z
  dsimp only
  rw [he,hw]
  exact ⟨pos_of_mul_pos_right ((abs_nonneg _).trans_lt hh) (by unfold tolerance; positivity),
    hh.le⟩

end Pythagorean.Bands

