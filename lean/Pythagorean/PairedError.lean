import Pythagorean.MovingOffsets
import Pythagorean.RotationDensity

/-!
# The additive problem on eight lines with moving constants
-/

noncomputable section

namespace Pythagorean.Gaussian

open Commuting Infinitesimal

variable {p q : ℕ} (t : Turn p) (u : Turn q) {z : Lattice}

def Turn.slope (t : Turn p) (z : Lattice) : ℝ :=
  (2 * ((t.apply z).1:ℝ) * ((t.apply z).2:ℝ) / (normSq (t.apply z):ℝ))^2

theorem Turn.slope_eq {w : Param} (h : location w = t.apply z) :
    t.slope z = ((lhs square w:ℚ):ℝ) := by
  change t.slope z = (((legOne w).val^2:ℚ):ℝ)
  have hh : (legOne w).val = (w.first:ℚ) / w.third := by
    change (posNat w.first).val / (posNat w.third).val = _
    rw [posNat_val w.first_pos,posNat_val w.third_pos]
  rw [hh,Turn.slope,← h]
  simp only [location,normSq,Param.first,Param.third]
  push_cast
  rfl

theorem coefficients (w : Param) :
    0 ≤ ((lhs square w:ℚ):ℝ) ∧ 0 ≤ ((rhs square w:ℚ):ℝ) ∧
    ((lhs square w:ℚ):ℝ) + ((rhs square w:ℚ):ℝ) = 1 := by
  refine ⟨?_,?_,by exact_mod_cast square_law.identity w⟩
  · exact Rat.cast_nonneg.mpr (sq_nonneg (legOne w).val)
  · exact Rat.cast_nonneg.mpr (sq_nonneg (legTwo w).val)

def closeRows (t : Turn p) (u : Turn q) (U : D → ℝ) (c c' : Bool → ℝ) (N : ℕ) (z : Lattice) :=
  let x := t.linearValue U c z false
  let y := t.linearValue U c z true
  let a := u.linearValue U c' z false
  let b := u.linearValue U c' z true
  t.sector N z ∧ u.sector N z ∧
    |evalRow (t.slope z) x y - evalRow (u.slope z) a b| <
      2 * tolerance N * rowSize x y a b

variable {l : ℕ} {U : D → ℝ} {d : Fin l → ℝ} {a b : ℝ}

theorem coupled {N : ℕ} (hs : 3 ≤ N) (hd : errorList U d)
    (h : paired t u (fun _ => approx U a b (tolerance N)) N z) :
    ∃ j : Choices l × Choices l,
      closeRows t u U (offsets p U a b d j.1) (offsets q U a b d j.2) N z := by
  obtain ⟨⟨w,hw,ha,he⟩,⟨w',hw',hb,he'⟩⟩ := h
  obtain ⟨i,h₁,h₂⟩ := t.expand_ratio hd a b he
  obtain ⟨j,h₃,h₄⟩ := u.expand_ratio hd a b he'
  refine ⟨(i,j),t.shape_sector hw he,u.shape_sector hw' he',?_⟩
  obtain ⟨ha₁,ha₂,ha₃⟩ := coefficients w
  obtain ⟨hb₁,hb₂,hb₃⟩ := coefficients w'
  have ht : 0 ≤ tolerance N := by unfold tolerance; positivity
  have hu : 4*tolerance N ≤ 1 := by
    rw [tolerance,← mul_div_assoc,div_le_iff₀ (by positivity)]
    have h₀ : (3:ℝ) ≤ N := by exact_mod_cast hs
    linarith
  simp only [approx,Set.mem_ofPred_eq,h₁,h₂,h₃,h₄] at ha hb
  rw [t.slope_eq he,u.slope_eq he']
  exact fit_difference ha₁ ha₂ ha₃ hb₁ hb₂ hb₃ ht hu ha hb

end Pythagorean.Gaussian

