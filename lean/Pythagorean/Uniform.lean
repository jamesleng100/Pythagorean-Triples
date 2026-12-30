import Pythagorean.Triangles

/-!
# The ordinary triangular sampling law

The parameter N indexes the triangle of side 2(N+1). This avoids the
empty triangle and supplies a square of (N+1)² admissible points.
-/

noncomputable section

namespace Pythagorean

open Filter Set
open scoped ENNReal

def Weights.uniform (s : Finset Param) (h : s.Nonempty) : Weights where
  shapes := s
  mass _ := (s.card : ℝ≥0∞)⁻¹
  total := by
    rw [Finset.sum_const,nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (by exact_mod_cast (Finset.card_pos.mpr h).ne') (by finiteness)

theorem Weights.uniform_mean (s : Finset Param) (h : s.Nonempty) (f : Param → ℝ) :
    (Weights.uniform s h).mean f = (∑ p ∈ s, f p) / s.card := by
  simp only [Weights.mean,Weights.uniform, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ← Finset.mul_sum,div_eq_mul_inv,mul_comm]

theorem triangle_card_lower (N : ℕ) : (N+1)^2 ≤ (triangle (2*(N+1))).card := by
  let j : Fin (N+1) × Fin (N+1) → ↥(triangle (2*(N+1))) := fun a =>
    ⟨⟨N+2+a.1.val, a.2.val+1, Nat.succ_pos _,by omega⟩,(mem_triangle _ _).mpr (by
      change N+2+a.1.val ≤ _
      omega)⟩
  have hj : Function.Injective j := by
    intro a b e
    have h₁ := congrArg (fun p => p.val.m) e
    have h₂ := congrArg (fun p => p.val.n) e
    change N+2+a.1.val = N+2+b.1.val at h₁
    change a.2.val+1 = b.2.val+1 at h₂
    exact Prod.ext (Fin.ext (Nat.add_left_cancel h₁)) (Fin.ext (Nat.add_right_cancel h₂))
  simpa only [Fintype.card_prod,Fintype.card_fin,Fintype.card_coe,sq] using
    Fintype.card_le_of_injective j hj

theorem triangle_nonempty (N : ℕ) : (triangle (2*(N+1))).Nonempty :=
  Finset.card_pos.mp (lt_of_lt_of_le (by positivity) (triangle_card_lower N))

def ordinary (N : ℕ) := Weights.uniform _ (triangle_nonempty N)

theorem ordinary_bound : GridBound ordinary atTop := by
  refine ⟨fun N => 2*(N+1), 4, tendsto_atTop.2 (fun b =>
    (eventually_ge_atTop b).mono (fun N hN => by dsimp; omega)), by norm_num, ?_⟩
  refine Eventually.of_forall fun N => ⟨fun p hp => (mem_triangle _ _).mp hp, fun p _ => ?_⟩
  change ((((triangle (2*(N+1))).card : ℝ≥0∞))⁻¹).toReal ≤ _
  rw [ENNReal.toReal_inv,ENNReal.toReal_natCast]
  have h : (N+1:ℝ)^2 ≤ ((triangle (2*(N+1))).card:ℝ) := by exact_mod_cast triangle_card_lower N
  push_cast
  calc
    _ ≤ ((N+1:ℝ)^2)⁻¹ := by
      simpa only [one_div] using one_div_le_one_div_of_le (by positivity) h
    _ = _ := by field_simp; ring

theorem ordinary_respects : RespectsTriangles ordinary atTop := ordinary_bound.respects

end Pythagorean
