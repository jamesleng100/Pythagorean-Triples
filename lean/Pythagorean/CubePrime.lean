import Pythagorean.CubeTransfer

/-!
# Uniform constants in the passage to a prime cyclic group
-/

noncomputable section

namespace Pythagorean.Cube

open Gaussian Sieve Filter

variable {a : Lattice} {M N C : ℕ} {δ : ℝ}

theorem Axis.tendsto_extent (u : Axis a) : Tendsto u.extent atTop atTop := by
  refine tendsto_atTop.2 fun n => ?_
  filter_upwards [eventually_ge_atTop (n*u.d)] with N hn
  exact ((Nat.le_div_iff_mul_le u.pos).mpr hn).trans (u.extent_bounds N).1

theorem Axis.prime_range (u : Axis a) (hn : 0 < u.extent N) (hc : 0 < C) :
    ∃ M : ℕ, M.Prime ∧ C*(N+1) < M ∧ M ≤ 2*C*(N+1) ∧ M ≤ (4*C*u.d)*u.extent N := by
  obtain ⟨M,hM,h₁,h₂⟩ := Nat.exists_prime_lt_and_le_two_mul (C*(N+1)) (by positivity)
  rw [← Nat.mul_assoc] at h₂
  refine ⟨M,hM,h₁,h₂,h₂.trans ?_⟩
  have hx : N < (u.extent N+1)*u.d :=
    (Nat.div_lt_iff_lt_mul u.pos).mp (Nat.lt_succ_of_le (u.extent_bounds N).1)
  calc
    2*C*(N+1) ≤ 2*C*((u.extent N+1)*u.d) := Nat.mul_le_mul_left _ hx
    _ ≤ 2*C*(2*u.extent N*u.d) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
    _ = 4*C*u.d*u.extent N := by ring

theorem plane_lower [Fact M.Prime] (hc : 0 < C) (hd : 0 < δ)
    (hM : M ≤ 2*C*(N+1)) {g : Plane M → ℂ} (h : δ * scale N ≤ ‖∑ x, g x‖) :
    δ / (2*(C:ℝ))^2 ≤ ‖cmean g‖ := by
  have hp : 0 < M := (Fact.out : M.Prime).pos
  have hm : (M:ℝ) ≤ 2*C*((N:ℝ)+1) := by exact_mod_cast hM
  rw [plane_norm,le_div_iff₀ (by positivity)]
  refine le_trans ?_ h
  calc
    δ / (2*(C:ℝ))^2 * (M:ℝ)^2 ≤
        δ / (2*(C:ℝ))^2 * (2*C*((N:ℝ)+1))^2 := by gcongr
    _ = δ * scale N := by rw [mul_pow (2*(C:ℝ)) ((N:ℝ)+1),← mul_assoc,div_mul_cancel₀ _ (by positivity),scale]

end Pythagorean.Cube

