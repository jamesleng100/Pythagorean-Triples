import Pythagorean.Action

/-!
# Real orthogonal representations and their positive definite functions
-/

noncomputable section

namespace Pythagorean.Spectrum

open scoped InnerProductSpace

structure Unitary (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] where
  T : D → V →ₗᵢ[ℝ] V
  one : ∀ v, T 1 v = v
  mul : ∀ q r v, T (q*r) v = T q (T r v)

namespace Unitary

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (S : Unitary V)

def corr (v : V) (q : D) := ⟪S.T q v,v⟫_ℝ / ‖v‖^2

theorem coefficient (q r : D) (v : V) :
    ⟪S.T q v,S.T r v⟫_ℝ = ⟪S.T (q/r) v,v⟫_ℝ := by
  rw [← (S.T r).inner_map_map (S.T (q/r) v) v,← S.mul,mul_comm r,div_mul_cancel]

theorem symmetric (v : V) (q : D) : S.corr v (q⁻¹) = S.corr v q := by
  have he := S.coefficient 1 q v
  rw [S.one,one_div,real_inner_comm] at he
  rw [corr,corr,he]

theorem corr_one {v : V} (hv : v ≠ 0) : S.corr v 1 = 1 := by
  rw [corr,S.one,real_inner_self_eq_norm_sq,div_self (by positivity)]

theorem positive (v : V) (F : Finset D) (f : D → ℝ) :
    0 ≤ ∑ a ∈ F, ∑ b ∈ F, f a * f b * S.corr v (a/b) := by
  have hh : 0 ≤ ⟪∑ a ∈ F, f a • S.T a v,∑ b ∈ F, f b • S.T b v⟫_ℝ :=
    real_inner_self_nonneg
  simp only [sum_inner,real_inner_smul_left] at hh
  simp only [inner_sum,Finset.mul_sum,real_inner_smul_right,
    S.coefficient,← mul_assoc] at hh
  simp only [corr,← mul_div_assoc,← Finset.sum_div]
  exact div_nonneg hh (sq_nonneg _)

end Unitary

end Pythagorean.Spectrum
