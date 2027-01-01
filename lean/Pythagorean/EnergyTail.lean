import Pythagorean.ChordError

/-!
# An explicit bound uniform in the inner side length

The constant multiplying the small-prime tail is absolute. The
coefficient on the large-prime tail may grow with the fixed grid.
-/

noncomputable section

namespace Pythagorean.Concentration

open Finset Sieve

def expense (θ : ℕ → ℝ) (s : Finset ℕ) := ∑ p ∈ s, cost θ p

def edge (N : ℕ) := (root N:ℝ)^2 * boundary (root N) N

namespace ShapeForm

variable (f : ShapeForm) {g : Grid} {Y N : ℕ}

theorem fluctuation_bound (χ : D →* Circle) (h : Range g N (root N) (band Y (root N))) :
    avg (fun x : Grid.Square N => f.fluctuation (angle χ) g Y x ^ 2) ≤
      4 * expense (angle χ) (band Y (root N)) + 3 * Real.pi^2 * edge N := by
  refine (f.variance_small h (angle χ) Real.pi (fun p _ => Complex.abs_arg_le_pi _)).trans ?_
  apply add_le_add
  · rw [expense,mul_sum]
    refine sum_le_sum fun p _ => ?_
    unfold cost
    have hh : 0 ≤ 1/(p:ℝ)^2 := by positivity
    simp only [div_eq_mul_inv] at hh ⊢
    linarith
  · have ha := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) _) (Nat.cast_le.mpr
      (band_size Y (root N))) 2
    exact (mul_le_mul_of_nonneg_right ha (by unfold boundary; positivity)).trans_eq
      (by unfold edge; ring)

theorem repeats_bound (θ : ℕ → ℝ) (h : Range g N (root N) (band Y (root N))) :
    avg (fun x : Grid.Square N => f.repeats g Y x) ≤
      3 * expense θ (band Y (root N)) + edge N := by
  unfold repeats
  rw [avg_sum]
  refine (sum_le_sum (fun p hp => f.square_error h hp)).trans ?_
  rw [sum_add_distrib,sum_const,nsmul_eq_mul]
  apply add_le_add
  · rw [expense,mul_sum]
    refine sum_le_sum fun p _ => ?_
    unfold cost
    have hh : 0 ≤ (θ p)^2/(p:ℝ) := by positivity
    simp only [div_eq_mul_inv] at hh ⊢
    linarith
  · refine mul_le_mul_of_nonneg_right ?_ (by unfold boundary; positivity)
    exact_mod_cast (band_size Y (root N)).trans (Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) _)

theorem error_bound (χ : D →* Circle) (hg : g.Q = modulus Y) (hy : 2 ≤ Y)
    (hu : 2*g.size^2 ≤ N+1) (hr : Y ≤ root N) :
    (avg (fun x : Grid.Square N => f.error χ g Y x))^2 ≤
      20 * expense (angle χ) (band Y (root N)) + (6 * Real.pi^2 + 4) * edge N +
      (1152 * packing g.size) * expense (angle χ) (big N) := by
  have h := small_range g hg hy N
  refine (avg_sq _).trans ((avg_mono (f.chord_error χ hr hu)).trans ?_)
  simp only [avg_add,avg_mul]
  have h₁ := f.fluctuation_bound χ h
  have h₂ := f.repeats_bound (angle χ) h
  have h₃ := f.large_energy g hg hu hr (angle χ)
  unfold expense at *
  linarith

end ShapeForm

end Pythagorean.Concentration

