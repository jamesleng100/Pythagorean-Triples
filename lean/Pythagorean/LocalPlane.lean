import Pythagorean.LocalWeights
import Pythagorean.CubeUniform

/-!
# A moving multiplicative phase times a periodic weight on the lattice
-/

noncomputable section

namespace Pythagorean.Residues

open Gaussian Principal Finset Pythagorean.Cube Filter Sieve
open scoped Classical Topology

variable {ι : Type} {P : Ultrafilter ι} {N : ι → ℕ} {Q R : ℕ}
    {L : Eight → Lattice}

theorem int_bound {n : ℕ} (hn : 0 < n) (χ : D →* Circle) : ‖intervalMean n χ‖ ≤ 1 := by
  have : Nonempty (Interval n) := interval_has hn
  exact mean_bound_one _

theorem int_product_bound {n : ℕ} (hn : 0 < n) (χ : Eight → D →* Circle) :
    ‖∏ j, intervalMean n (χ j)‖ ≤ 1 := by
  rw [norm_prod]
  exact prod_le_one (fun _ _ => norm_nonneg _) (fun _ _ => int_bound hn _)

theorem modulated_plane [NeZero R] (hs : Structure) (hL : Separate L) (h : Q.Coprime R)
    (r : Plane Q) (hn : ∀ k, 0 < N k) (ht : Tendsto N P atTop)
    (χ : ι → Eight → D →* Circle)
    (hχ : ∀ i, Signal.TendsOne (planeData P N hn ht (fun k => χ k i)))
    (w : ι → Plane R → ℂ) (hw : ∀ k t, ‖w k t‖ ≤ 1) :
    Tendsto (fun k => weighted L r (N k) (χ k) (w k) -
      cmean (w k) * ((∏ j, intervalMean (N k) (χ k j)) * total L r (N k) 1)) P (𝓝 0) := by
  simp_rw [weighted_sum h]
  refine modulate hw fun t => ?_
  have hu := hs.moving hL (fine h r t) hn ht χ hχ
  have he := (Complex.continuous_ofReal.tendsto _).comp ((fine_limit hL h r t).comp ht)
  simp only [Function.comp_def,Complex.ofReal_sub,Complex.ofReal_div,Complex.ofReal_natCast,
    Complex.ofReal_zero] at he
  have hx := hu.add (bounded_mul_zero (fun k => int_product_bound (hn k) (χ k)) he)
  rw [add_zero] at hx
  refine hx.congr' (Eventually.of_forall fun k => ?_)
  simp only [Cube.error,total_mass,mass,Complex.ofReal_div,Complex.ofReal_natCast]
  ring

end Pythagorean.Residues

