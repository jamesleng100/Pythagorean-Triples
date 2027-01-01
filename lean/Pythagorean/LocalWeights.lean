import Pythagorean.LocalCRT
import Pythagorean.CubeMoving

/-!
# Multiplying cell tests by varying bounded functions of a fixed residue
-/

noncomputable section

namespace Pythagorean.Residues

open Gaussian Principal Finset Pythagorean.Cube Filter Sieve
open scoped Classical Topology

variable {ι I : Type} [Fintype I] {P : Filter ι} {Q R : ℕ}

theorem bounded_mul_zero {a b : ι → ℂ} {C : ℝ}
    (ha : ∀ k, ‖a k‖ ≤ C) (hb : Tendsto b P (𝓝 0)) :
    Tendsto (fun k => a k * b k) P (𝓝 0) := by
  have ht := hb.norm.const_mul C
  rw [norm_zero,mul_zero] at ht
  refine squeeze_zero_norm (fun k => ?_) ht
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (ha k) (norm_nonneg _)

theorem modulate {A : ι → ℂ} {F : ι → I → ℂ} {w : ι → I → ℂ}
    (hw : ∀ k t, ‖w k t‖ ≤ 1)
    (h : ∀ t, Tendsto (fun k => F k t - A k / Fintype.card I) P (𝓝 0)) :
    Tendsto (fun k => (∑ t, w k t * F k t) - cmean (w k) * A k) P (𝓝 0) := by
  have ht := tendsto_finsetSum univ fun t _ =>
    bounded_mul_zero (fun k => hw k t) (h t)
  rw [sum_const_zero] at ht
  refine ht.congr' (Eventually.of_forall fun k => ?_)
  simp only [mul_sub,sum_sub_distrib,← sum_mul,cmean]
  ring

def weighted (L : Eight → Lattice) (r : Plane Q) (N : ℕ)
    (χ : Eight → D →* Circle) (w : Plane R → ℂ) :=
  (∑ z ∈ points L r N, w (reduce R z) * ∏ j, (χ j (inputs L z j):ℂ)) / (scale N:ℂ)

theorem weighted_sum [NeZero R] (h : Q.Coprime R) (L : Eight → Lattice)
    (r : Plane Q) (N : ℕ) (χ : Eight → D →* Circle) (w : Plane R → ℂ) :
    weighted L r N χ w = ∑ t, w t * total L (fine h r t) N χ := by
  simp only [weighted,Pythagorean.Cube.total,cellSum,← mul_div_assoc,← Finset.sum_div,fine_points,mul_sum]
  congr 1
  rw [← sum_classes (points L r N) (reduce R)
    (fun z => w (reduce R z) * ∏ j, (χ j (inputs L z j):ℂ))]
  refine sum_congr rfl fun t _ => sum_congr rfl fun z hz => ?_
  rw [(mem_filter.mp hz).2]

theorem total_mass (L : Eight → Lattice) (r : Plane Q) (N : ℕ) :
    total L r N 1 = (mass L r N : ℂ) := by
  rw [total_one,mass,Complex.ofReal_div,Complex.ofReal_natCast]

end Pythagorean.Residues

