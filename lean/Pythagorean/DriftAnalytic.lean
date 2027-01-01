import Pythagorean.DriftRay
import Pythagorean.DriftSingular

/-!
# The logarithmic part of a rotated row as a function of the ray
-/

noncomputable section

namespace Pythagorean.Drift

open Gaussian Infinitesimal Set Real

variable {p : ℕ} (t : Turn p) (β a b : ℝ)

def firstLog (r : ℝ) := log (X t r) + log (Y t r)

def secondLog (r : ℝ) := log (X t r-Y t r) + log (X t r+Y t r)

def angular (r : ℝ) :=
  evalRow (rate t r) (a + β * firstLog t r) (b + β * secondLog t r)

def smooth (r : ℝ) :=
  evalRow (rate t r) (a + β * log (X t r)) (b + β * secondLog t r)

def front (r : ℝ) :=
  (2 * X t r * t.a / (X t r ^ 2 + Y t r ^ 2))^2

theorem angular_split (r : ℝ) :
    angular t β a b r = smooth t β a b r + rate t r * β * log (Y t r) := by
  simp only [angular,smooth,evalRow,firstLog]
  ring

variable {r : ℝ}

theorem ax : AnalyticAt ℝ (X t) r := by unfold X; fun_prop

theorem ay : AnalyticAt ℝ (Y t) r := by unfold Y; fun_prop

theorem rate_analytic (hx : 0 < X t r) : AnalyticAt ℝ (rate t) r := by
  have hd : X t r ^ 2 + Y t r ^ 2 ≠ 0 := by positivity
  exact (((((analyticAt_const (v := (2:ℝ))).mul (ax t)).mul (ay t)).div
    (((ax t).pow 2).add ((ay t).pow 2)) hd).pow 2)

theorem front_analytic (hx : 0 < X t r) : AnalyticAt ℝ (front t) r := by
  have hd : X t r ^ 2 + Y t r ^ 2 ≠ 0 := by positivity
  exact (((((analyticAt_const (v := (2:ℝ))).mul (ax t)).mul (analyticAt_const (v := (t.a:ℝ)))).div
    (((ax t).pow 2).add ((ay t).pow 2)) hd).pow 2)

theorem second_analytic (hm : 0 < X t r - Y t r) (hp : 0 < X t r + Y t r) :
    AnalyticAt ℝ (secondLog t) r :=
  (((ax t).sub (ay t)).log hm).add (((ax t).add (ay t)).log hp)

theorem smooth_analytic (hx : 0 < X t r) (hm : 0 < X t r - Y t r) (hp : 0 < X t r + Y t r) :
    AnalyticAt ℝ (smooth t β a b) r := by
  have h₁ : AnalyticAt ℝ (fun x => a + β * log (X t x)) r :=
    analyticAt_const.add (analyticAt_const.mul ((ax t).log hx))
  have h₂ : AnalyticAt ℝ (fun x => b + β * secondLog t x) r :=
    analyticAt_const.add (analyticAt_const.mul (second_analytic t hm hp))
  exact h₂.add ((rate_analytic t hx).mul (h₁.sub h₂))

theorem angular_analytic (hr : r ∈ Ioo (lower t) (upper t)) :
    AnalyticAt ℝ (angular t β a b) r := by
  obtain ⟨hy,h⟩ := (inside_iff t r).mp hr
  have hx := hy.trans h
  have he : angular t β a b =
      fun x => smooth t β a b x + rate t x * β * log (Y t x) := funext (angular_split t β a b)
  rw [he]
  exact (smooth_analytic t β a b hx (sub_pos.mpr h) (add_pos hx hy)).add
    (((rate_analytic t hx).mul analyticAt_const).mul ((ay t).log hy))

theorem Y_shift (x : ℝ) : Y t (lower t+x) = t.a*x := by
  have he := Y_lower t
  unfold Y at *
  linarith

theorem rate_at_boundary (x : ℝ) :
    rate t (lower t+x) = front t (lower t+x) * x^2 := by
  rw [rate,front,Y_shift]
  ring

theorem front_pos : 0 < front t (lower t) := by
  have h := X_lower t
  have ha := a_pos t
  unfold front
  positivity

end Pythagorean.Drift

