import Pythagorean.DriftCoordinates
import Pythagorean.BandNormalize

/-!
# Taking differences before passing to the torus
-/

noncomputable section

namespace Pythagorean.Drift

open Gaussian Principal Bands Infinitesimal Deviations Finset

def base : Four := (true,true)

def delta (v : Four → ℝ) (j : Four) := v j - v base

theorem delta_width (v : Four → ℝ) : width (delta v) = width v := by
  simp only [width,rowSize,delta,sub_sub_sub_cancel_right]

theorem delta_contrast (s t : ℝ) (v : Four → ℝ) :
    contrast s t (delta v) = contrast s t v := by
  simp only [contrast,evalRow,delta]
  ring

theorem delta_bound (v : Four → ℝ) (j : Four) : |delta v j| ≤ width v := by
  have h₁ := abs_nonneg (v (false,false) - v (false,true))
  have h₂ := abs_nonneg (v (true,false) - v (true,true))
  have h₃ := abs_nonneg (v (false,true) - v (true,true))
  have h₄ := abs_sub_le (v (false,false)) (v (false,true)) (v (true,true))
  rcases j with ⟨a,b⟩
  cases a <;> cases b <;> simp only [delta,base,width,rowSize,sub_self,abs_zero] <;> linarith

def logs (x : Eight → D) := delta (entry Local.arch 0 x)

variable {k : ℕ} {U : D → ℝ} {B : ℝ}

def offset (C : Four → ℝ) (i : Index k) (j : Four) := if i = none then C j else 0

def original (s : Split U k B) (C : Four → ℝ) (x : Eight → D) (j : Four) (i : Index k) :=
  delta (entry (s.coord i) (offset C i) x) j

def corrected (s : Split U k B) (C : Four → ℝ) (γ : Index k → ℝ) (x : Eight → D)
    (j : Four) (i : Index k) :=
  original s C x j i - γ i * logs x j

theorem original_eq (s : Split U k B) (C : Four → ℝ) (x : Eight → D) (j : Four) :
    linear s.coef (original s C x j) = delta (entry U C x) j := by
  have he (r : Four) : linear s.coef (fun i => entry (s.coord i) (offset C i) x r) =
      entry U C x r := by
    simp only [entry,linear_add,s.recover]
    simp [linear,offset]
  unfold original delta
  rw [linear_sub,he,he]

theorem restore (s : Split U k B) (C : Four → ℝ) (γ : Index k → ℝ) (x : Eight → D) (j : Four) :
    linear s.coef (corrected s C γ x j) + linear s.coef γ * logs x j =
    delta (entry U C x) j := by
  unfold corrected
  rw [linear_sub,linear_mul,original_eq,sub_add_cancel]

theorem original_small (s : Split U k B) (C : Four → ℝ) (x : Eight → D) (j : Four)
    (i : Fin k) : |original s C x j (some i)| ≤ 4*B := by
  have h (r : Four) : |s.w i (x (r,false)) + s.w i (x (r,true))| ≤ 2*B := by
    exact (abs_add_le _ _).trans ((add_le_add (s.small _ _) (s.small _ _)).trans_eq
      (by ring))
  simp only [original,delta,entry,offset,reduceCtorEq,if_false,zero_add,Split.coord]
  exact (abs_sub _ _).trans ((add_le_add (h j) (h base)).trans_eq (show 2*B+2*B = 4*B by ring))

end Pythagorean.Drift

