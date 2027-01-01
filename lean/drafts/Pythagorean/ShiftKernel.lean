import Pythagorean.ShiftSlope

/-!
# One kernel and one step for the entire mixture, independent of the multiplicative phase
-/

noncomputable section

namespace Pythagorean.Cube

open Sieve Concentration Finset Filter
open scoped Topology ComplexConjugate

namespace Shift

variable {L d M A R Q : ℕ} [Fact M.Prime] {C : ℝ}

theorem single_kernel (h₀ : 0 < d) (hd : d < M) (hl : 0 < L) (hm : L ≤ M)
    (hc : (M:ℝ)/L ≤ C) : Kernel d (C + 2*C^2) (mass M (step d L)) := by
  have hn : (d:ZMod M) ≠ 0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff]
    exact fun h => hd.not_ge (Nat.le_of_dvd h₀ h)
  have hp : 0 ≤ (M:ℝ)/L := by positivity
  exact ⟨fun x => (step_bound hn hm hl x).trans (hc.trans (le_add_of_nonneg_right
    (by positivity))),fun x => (step_slope hn hm hl x).trans
      ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp hc 2) (by norm_num)).trans
        (le_add_of_nonneg_left (hp.trans hc)))⟩

theorem enlarge {K : ZMod M → ℂ} (h : Kernel d C K) (hc : 0 ≤ C) (hq : 0 < Q) (hd : d ∣ Q) :
    Kernel Q ((Q:ℝ)*C) K := by
  have hp : (1:ℝ) ≤ Q := by exact_mod_cast hq
  refine ⟨fun x => (h.bounded x).trans (le_mul_of_one_le_left hc hp),fun x => ?_⟩
  obtain ⟨a,he⟩ := exists_eq_mul_left_of_dvd hd
  have ha : a ≤ Q := Nat.le_of_dvd hq ⟨d,he⟩
  have hg := h.walk x a
  rw [← he] at hg
  exact hg.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ha) hc)

namespace Pool

variable (P : Pool)

theorem mass_eq (A L : ℕ) (x : ZMod M) :
    mass M (P.tiles A L) x = cmean fun i => mass M (step (A*P.v i) L) x := by
  simp only [mass,tiles]
  rw [Sieve.mean_prod,Sieve.mean_mul]

theorem kernel (ha : 0 < A) (hR : ∀ i, P.v i ≤ R) (hM : A*R < M)
    (hl : 0 < L) (hm : L ≤ M) (hc : (M:ℝ)/L ≤ C) :
    Kernel (Nat.factorial (A*R)) ((Nat.factorial (A*R):ℝ)*(C + 2*C^2))
      (mass M (P.tiles A L)) := by
  let Q := Nat.factorial (A*R)
  let B := (Q:ℝ)*(C + 2*C^2)
  have hC := (show 0 ≤ (M:ℝ)/L by positivity).trans hc
  have ht (i) : Kernel Q B (mass M (step (A*P.v i) L)) := by
    have hd := Nat.mul_le_mul_left A (hR i)
    have hp := Nat.mul_pos ha (P.pos i)
    exact enlarge (single_kernel hp (hd.trans_lt hM) hl hm hc)
      (by positivity) (Nat.factorial_pos _) (Nat.dvd_factorial hp hd)
  constructor
  · intro x
    rw [P.mass_eq]
    exact Sieve.mean_bound fun i => (ht i).bounded x
  intro x
  have hmp : 0 < (M:ℝ) := by exact_mod_cast (Fact.out : M.Prime).pos
  rw [P.mass_eq,P.mass_eq,← Sieve.mean_sub,← le_div_iff₀ hmp]
  exact Sieve.mean_bound fun i => (le_div_iff₀ hmp).mpr ((ht i).slow _)

end Pool

end Shift
end Pythagorean.Cube

