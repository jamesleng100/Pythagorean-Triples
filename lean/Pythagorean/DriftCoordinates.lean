import Pythagorean.DefectSplit

/-!
# Splitting with coefficients in a compact interval

Absorb integer multiples of the bounded coordinates into one additional
coordinate. Its defect remains integral and its size will be controlled
on the annulus after taking differences.
-/

noncomputable section

namespace Pythagorean

open Finset

variable {k : ℕ}

namespace Drift

abbrev Index (k : ℕ) := Option (Fin k)

def linear (b : Fin k → ℝ) (x : Index k → ℝ) :=
  x none + ∑ j, b j * x (some j)

theorem continuous_linear : Continuous (fun p : (Fin k → ℝ) × (Index k → ℝ) =>
    linear p.1 p.2) := by
  unfold linear
  fun_prop

theorem linear_add (b : Fin k → ℝ) (x y : Index k → ℝ) :
    linear b (fun j => x j + y j) = linear b x + linear b y := by
  simp only [linear,mul_add,sum_add_distrib]
  ring

theorem linear_sub (b : Fin k → ℝ) (x y : Index k → ℝ) :
    linear b (fun j => x j - y j) = linear b x - linear b y := by
  simp only [linear,mul_sub,sum_sub_distrib]
  ring

theorem linear_mul (b : Fin k → ℝ) (x : Index k → ℝ) (r : ℝ) :
    linear b (fun j => x j * r) = linear b x * r := by
  simp only [linear,add_mul,sum_mul,mul_assoc]

end Drift

namespace Deviations.Split

open Drift

variable {U : D → ℝ} {C : ℝ} (s : Split U k C)

def coord : Drift.Index k → D → ℝ
  | none => fun q => s.h q + ∑ j, (⌊s.a j⌋:ℝ) * s.w j q
  | some j => s.w j

def coef (j : Fin k) := Int.fract (s.a j)

theorem coef_mem (j : Fin k) : s.coef j ∈ Set.Icc (0:ℝ) 1 :=
  ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩

theorem integral_coord (i : Drift.Index k) : Integral (s.coord i) := by
  cases i with
  | some j => exact s.integral j
  | none =>
    intro x y
    choose n hn using fun j => s.integral j x y
    refine ⟨∑ j, ⌊s.a j⌋ * n j,?_⟩
    have he : (∑ j, (⌊s.a j⌋:ℝ) * s.w j (x*y)) -
        (∑ j, (⌊s.a j⌋:ℝ) * s.w j x) - (∑ j, (⌊s.a j⌋:ℝ) * s.w j y) =
        ((∑ j, ⌊s.a j⌋ * n j:ℤ):ℝ) := by
      rw [← sum_sub_distrib,← sum_sub_distrib,Int.cast_sum]
      exact sum_congr rfl fun j _ => by rw [← mul_sub,← mul_sub,hn,Int.cast_mul]
    simp only [coord,s.hom]
    linarith only [he]

theorem recover (q : D) : linear s.coef (fun j => s.coord j q) = U q := by
  rw [s.total q]
  simp only [linear,coord,coef,add_assoc,← sum_add_distrib]
  apply congrArg (s.h q + ·)
  refine sum_congr rfl fun j _ => ?_
  rw [← add_mul,Int.floor_add_fract]

end Deviations.Split

end Pythagorean

