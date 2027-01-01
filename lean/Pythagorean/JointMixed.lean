import Pythagorean.JointBilinear

/-!
# Restoring the mean of the second vector

Only symmetry of the real pairing is used to take the difference
inside the cut. No continuity of the cut beyond its norm bound is needed.
-/

noncomputable section

namespace Pythagorean.Joint.Cut

open Filter Sieve Successive Spectrum Concentration
open scoped Topology InnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (R : Cut V) (S : Spectrum.Unitary V) (γ : D →* Circle)
  (u : Double V) (v : V)

theorem split (i : Five) :
    (weights i).mean (fun p => ⟪S.T (legOne p) u.fst,R.op (S.T (legTwo p) v)⟫_ℝ) =
    avg (R.variation S u v i) +
      ⟪S.avg (weights i) legOne u.fst,R.op (S.avg (weights i) legTwo v)⟫_ℝ := by
  rw [S.inner_avg,← sub_eq_iff_eq_add,← Weights.mean_sub,← shape_mean]
  congr 1
  funext x
  unfold variation residual
  rw [R.flip,R.flip (S.T (s i x) u.fst),R.flip (S.T (s i x) u.fst),inner_sub_left]

theorem mixed (hs : Cube.Structure) (hu : (S.twist γ).Fixed weights five legTwo u)
    (hc : Tendsto (fun i => S.avg (weights i) legOne u.fst) five (𝓝 0)) :
    Tendsto (fun i => (weights i).mean fun p =>
      ⟪S.T (legOne p) u.fst,R.op (S.T (legTwo p) v)⟫_ℝ) five (𝓝 0) := by
  have ht := hc.norm.mul_const ‖v‖
  rw [norm_zero,zero_mul] at ht
  have hm : Tendsto (fun i =>
      ⟪S.avg (weights i) legOne u.fst,R.op (S.avg (weights i) legTwo v)⟫_ℝ) five (𝓝 0) := by
    refine squeeze_zero_norm (fun i => ?_) ht
    rw [Real.norm_eq_abs]
    exact (R.contraction _ _).trans
      (mul_le_mul_of_nonneg_left (Polynomial.bound _ _ _ _) (norm_nonneg _))
  have hh := (R.fluctuation S γ u v hs hu).add hm
  rw [add_zero] at hh
  exact hh.congr' (Eventually.of_forall fun i => (R.split S u v i).symm)

end Pythagorean.Joint.Cut

