import Pythagorean.Averages

/-!
# Finite weighted means
-/

noncomputable section

namespace Pythagorean.Weights

open MeasureTheory Set Filter
open scoped ENNReal Topology

variable (w : Weights)

theorem sum_toReal : ∑ p ∈ w.shapes, (w.mass p).toReal = 1 := by
  rw [← ENNReal.toReal_sum (fun p hp => w.mass_finite hp), w.total, ENNReal.toReal_one]

@[simp] theorem mean_const (c : ℝ) : w.mean (fun _ => c) = c := by
  rw [mean, ← Finset.sum_mul, w.sum_toReal, one_mul]

theorem mean_add (f g : Param → ℝ) :
    w.mean (fun p => f p + g p) = w.mean f + w.mean g := by
  simp only [mean, mul_add, Finset.sum_add_distrib]

theorem mean_mul (c : ℝ) (f : Param → ℝ) :
    w.mean (fun p => c * f p) = c * w.mean f := by
  unfold mean
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem mean_congr {f g : Param → ℝ} (he : ∀ p ∈ w.shapes, f p = g p) :
    w.mean f = w.mean g :=
  Finset.sum_congr rfl fun p hp => congrArg ((w.mass p).toReal * ·) (he p hp)

theorem square_mean_le (f : Param → ℝ) : (w.mean f)^2 ≤ w.mean (fun p => (f p)^2) := by
  let a := w.mean f
  have h : w.mean (fun p => 2*a*f p) ≤ w.mean (fun p => (f p)^2 + a^2) :=
    w.mean_mono fun p => by nlinarith [sq_nonneg (f p - a)]
  rw [mean_mul, mean_add, mean_const] at h
  unfold a at h
  linarith

theorem toReal_apply_law {V : Type*} [MeasurableSpace V] {ν : Measure V} [IsFiniteMeasure ν]
    (S : Action ν) {E : Set (Three V)} (he : MeasurableSet E) :
    (w.law S).real E = w.mean fun p => ν.real (S.sample p ⁻¹' E) := by
  unfold Measure.real
  rw [apply_law _ _ he, ENNReal.toReal_sum]
  · exact Finset.sum_congr rfl fun p _ => ENNReal.toReal_mul
  · intro p hp
    exact ENNReal.mul_ne_top (w.mass_finite hp) (measure_ne_top _ _)

end Pythagorean.Weights

