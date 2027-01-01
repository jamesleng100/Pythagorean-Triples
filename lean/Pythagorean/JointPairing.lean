import Pythagorean.JointNoiseLimit
import Pythagorean.TwistedAction

/-!
# A bilinear estimate on the two coordinates of a twisted real action
-/

noncomputable section

namespace Pythagorean.Joint

open Filter Sieve Successive Spectrum Concentration
open scoped Topology InnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The intended application is multiplication by an indicator in real L². -/
structure Cut (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] where
  op : V → V
  bounded : ∀ v, ‖op v‖ ≤ ‖v‖
  flip : ∀ v w, ⟪v,op w⟫_ℝ = ⟪w,op v⟫_ℝ

namespace Cut

variable (R : Cut V) (S : Spectrum.Unitary V) (γ : D →* Circle)

theorem contraction (u v : V) : |⟪u,R.op v⟫_ℝ| ≤ ‖u‖*‖v‖ :=
  (abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left (R.bounded v) (norm_nonneg _))

def combine (z : Circle) (u : Double V) (w : V) :=
  (z:ℂ).re * ⟪u.fst,R.op w⟫_ℝ + (z:ℂ).im * ⟪u.snd,R.op w⟫_ℝ

theorem component_error {a : ℝ} (ha : |a| ≤ 1) (u v w : V) :
    |a*⟪u,R.op w⟫_ℝ - a*⟪v,R.op w⟫_ℝ| ≤ ‖u-v‖ * ‖w‖ := by
  rw [← mul_sub,← inner_sub_left,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) ha).trans (R.contraction _ _)

theorem combine_error (z : Circle) (u v : Double V) (w : V) :
    |R.combine z u w - R.combine z v w| ≤ 2 * ‖u-v‖ * ‖w‖ := by
  have h₁ := R.component_error (component_bound false z) u.fst v.fst w
  have h₂ := R.component_error (component_bound true z) u.snd v.snd w
  have hh := WithLp.norm_fst_le V (u-v)
  have ht := WithLp.norm_snd_le V (u-v)
  rw [WithLp.sub_fst] at hh
  rw [WithLp.sub_snd] at ht
  unfold combine
  rw [add_sub_add_comm]
  refine (abs_add_le _ _).trans ((add_le_add h₁ h₂).trans ?_)
  have := add_le_add (mul_le_mul_of_nonneg_right hh (norm_nonneg w))
    (mul_le_mul_of_nonneg_right ht (norm_nonneg w))
  linarith

theorem replace_twist (a : D) (u v : Double V) (w : V) :
    |⟪S.T a u.fst,R.op w⟫_ℝ - R.combine (γ a) v w| ≤
      2 * ‖(S.twist γ).T a u - v‖ * ‖w‖ := by
  rw [S.untwist γ a u,inner_add_left,real_inner_smul_left,real_inner_smul_left]
  exact R.combine_error _ _ _ _

def residual (v : V) (i : Five) (x : Sample i) :=
  S.T (t i x) v - S.avg (weights i) legTwo v

theorem residual_bound (v : V) (i : Five) (x : Sample i) :
    ‖residual S v i x‖ ≤ 2*‖v‖ := by
  rw [two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (LinearIsometry.norm_map _ _).le
    (Polynomial.bound S _ _ _))

theorem one_component (v w : V) (b : Bool) (i : Five) (x : Sample i) :
    |avg (fun y => signedWeight γ b i x y * ⟪w,R.op (residual S v i (refresh i x y))⟫_ℝ)| ≤
      ‖(noise γ b i x).apply S v‖ * ‖w‖ := by
  have he := R.contraction ((noise γ b i x).apply S v) w
  rw [noise_inner] at he
  simp only [R.flip w,residual]
  exact he

end Cut

end Pythagorean.Joint

