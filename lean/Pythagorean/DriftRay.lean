import Pythagorean.PairedError
import Pythagorean.LineSeparation

/-!
# The angular coordinate and the two squared slopes

Write a lattice point on a ray as a positive multiple of (1,r).
Each positive sector is an interval. At its left endpoint its squared
slope has derivative zero, whereas the other derivative is strictly
positive if the endpoint lies inside the other sector.
-/

noncomputable section

namespace Pythagorean.Drift

open Gaussian Set

variable {p q : ℕ} (t : Turn p) (u : Turn q)

def X (r : ℝ) := (t.a:ℝ) - t.b * r
def Y (r : ℝ) := (t.b:ℝ) + t.a * r
def lower := -(t.b:ℝ) / t.a
def upper := ((t.a:ℝ)-t.b) / (t.a+t.b)

def rate (r : ℝ) := (2*X t r*Y t r/(X t r ^ 2 + Y t r ^ 2))^2

def velocity (r : ℝ) := 8*X t r*Y t r * (X t r ^ 2 - Y t r ^ 2) *
  (t.a * X t r + t.b * Y t r) / (X t r ^ 2 + Y t r ^ 2)^3

theorem a_pos : 0 < (t.a:ℝ) := by exact_mod_cast t.pos

theorem lower_ne (h : p ≠ q) : lower t ≠ lower u := by
  intro he
  have hd := t.distinct_turns u h .y .y
  simp only [det,Turn.coeff] at hd
  unfold lower at he
  rw [div_eq_div_iff (a_pos t).ne' (a_pos u).ne'] at he
  apply hd
  rw [sub_eq_zero]
  have hh : (t.b:ℝ) * u.a = u.b * t.a := by linarith
  rw [mul_comm (t.a:ℤ)]
  exact_mod_cast hh

theorem Y_pos_iff (r : ℝ) : 0 < Y t r ↔ lower t < r := by
  rw [lower,div_lt_iff₀ (a_pos t),Y]
  constructor <;> intro h <;> linarith

theorem minus_pos_iff (r : ℝ) : 0 < X t r - Y t r ↔ r < upper t := by
  have hp := a_pos t
  rw [upper,lt_div_iff₀ (by positivity),X,Y]
  constructor <;> intro h <;> linarith

theorem inside_iff (r : ℝ) :
    r ∈ Ioo (lower t) (upper t) ↔ 0 < Y t r ∧ Y t r < X t r := by
  rw [mem_Ioo,← Y_pos_iff,← minus_pos_iff,sub_pos]

theorem Y_lower : Y t (lower t) = 0 := by
  rw [Y,lower,mul_div_cancel₀ _ (a_pos t).ne',add_neg_cancel]

theorem X_lower : 0 < X t (lower t) := by
  have hb : lower t ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by simp) (a_pos t).le
  exact sub_pos.mpr ((mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hb).trans_lt (a_pos t))

theorem rate_lower : rate t (lower t) = 0 := by simp [rate,Y_lower]

theorem velocity_lower : velocity t (lower t) = 0 := by simp [velocity,Y_lower]

theorem rate_derivative {r : ℝ} (hx : 0 < X t r) :
    HasDerivAt (rate t) (velocity t r) r := by
  have h₁ : HasDerivAt (X t) (-(t.b:ℝ)) r := by
    simpa only [mul_one] using! ((hasDerivAt_id' r).const_mul (t.b:ℝ)).const_sub (t.a:ℝ)
  have h₂ : HasDerivAt (Y t) (t.a:ℝ) r := by
    simpa only [mul_one] using! ((hasDerivAt_id' r).const_mul (t.a:ℝ)).const_add (t.b:ℝ)
  have h₃ : X t r ^ 2 + Y t r ^ 2 ≠ 0 := by positivity
  have h := ((((h₁.const_mul 2).mul h₂).div ((h₁.pow 2).add (h₂.pow 2)) h₃).pow 2)
  convert h using 1 <;> try rfl
  unfold velocity
  norm_num
  field_simp
  ring

theorem rate_strict {r : ℝ} (hr : r ∈ Ioo (lower t) (upper t)) :
    0 < rate t r ∧ 0 < velocity t r := by
  obtain ⟨hy,h⟩ := (inside_iff t _).mp hr
  have hx := hy.trans h
  have h₁ : 0 < X t r ^ 2 - Y t r ^ 2 := sub_pos.mpr (by nlinarith)
  have hp := a_pos t
  unfold rate velocity
  constructor <;> positivity

end Pythagorean.Drift

