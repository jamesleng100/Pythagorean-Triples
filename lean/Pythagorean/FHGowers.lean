import Pythagorean.HKMoment

/-!
# The usual normalization of the Gowers uniformity norms
-/

noncomputable section

namespace Pythagorean.Cube.FH

open Filter Finset Sieve Concentration
open scoped Topology ComplexConjugate

variable {X : Type} [AddCommGroup X] [Fintype X]

/-- Only positive orders are used. Internally, moment d u is the
2^(d+1)-st power of the Gowers norm of order d+1. -/
def gowers (s : ℕ) (u : X → ℂ) :=
  (moment (s-1) u) ^ (((2^s:ℕ):ℝ)⁻¹)

theorem gowers_pow (s : ℕ) (u : X → ℂ) :
    (gowers s u)^(2^s) = moment (s-1) u :=
  Real.rpow_inv_natCast_pow (Scale.moment_nn _ _) (by positivity : (2:ℕ)^s ≠ 0)

theorem gowers_one (u : X → ℂ) : gowers 1 u = ‖cmean u‖ := by
  change (‖cmean u‖^2) ^ (((2:ℕ):ℝ)⁻¹) = ‖cmean u‖
  exact Real.pow_rpow_inv_natCast (norm_nonneg _) (by decide : (2:ℕ) ≠ 0)

theorem gowers_step {s : ℕ} (hs : 0 < s) (u : X → ℂ) :
    (gowers (s+1) u)^(2^(s+1)) =
      avg (fun h => (gowers s (diff h u))^(2^s)) := by
  simp only [gowers_pow,Nat.add_sub_cancel]
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
  rfl

theorem gowers_le_iff (s : ℕ) (u : X → ℂ) {ε : ℝ} (he : 0 ≤ ε) :
    gowers s u ≤ ε ↔ moment (s-1) u ≤ ε^(2^s) := by
  rw [← gowers_pow]
  constructor
  · exact fun h => pow_le_pow_left₀ (Real.rpow_nonneg (Scale.moment_nn _ _) _) h _
  exact fun h => le_of_not_gt fun h' => h.not_gt (pow_lt_pow_left₀ h' he (by positivity))

end Pythagorean.Cube.FH
