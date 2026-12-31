import Pythagorean.SmallPrime

/-!
# A cutoff separating the two prime ranges

We use the integer eighth root. After the covariance expansion the
boundary error has size at most a constant times H⁴/(N+1).
-/

noncomputable section

namespace Pythagorean.Concentration

open Filter
open scoped Topology

def root (N : ℕ) := Nat.sqrt (Nat.sqrt (Nat.sqrt (N+1)))

theorem le_root (k N : ℕ) : k ≤ root N ↔ k^8 ≤ N+1 := by
  rw [root,Nat.le_sqrt',Nat.le_sqrt',Nat.le_sqrt',← pow_mul,← pow_mul]

theorem root_lower (N : ℕ) : root N ^ 8 ≤ N+1 := (le_root _ _).mp le_rfl

theorem root_pos (N : ℕ) : 0 < root N :=
  (le_root 1 N).mpr (by simp)

theorem root_square (N : ℕ) : root N ^ 2 ≤ N+1 :=
  (Nat.pow_le_pow_right (root_pos N) (by decide : 2 ≤ 8)).trans (root_lower N)

theorem root_upper (N : ℕ) : N+1 < (root N + 1)^8 :=
  lt_of_not_ge (mt (le_root _ _).mpr (Nat.not_succ_le_self _))

theorem root_tendsto : Tendsto root atTop atTop := by
  apply tendsto_atTop.2
  intro k
  filter_upwards [eventually_ge_atTop (k^8)] with n hn
  exact (le_root k n).mpr (hn.trans (Nat.le_succ n))

theorem boundary_limit :
    Tendsto (fun N => (root N:ℝ)^2 * boundary (root N) N) atTop (𝓝 0) := by
  have ht : Tendsto (fun N => (root N:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp root_tendsto
  have hh := (tendsto_const_nhds (x := (3:ℝ))).div_atTop
    ((tendsto_pow_atTop (by decide : (4:ℕ) ≠ 0)).comp ht)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh
    (fun i => by unfold boundary; positivity) ?_
  intro i
  have h₁ := root_pos i
  have hs : (root i:ℝ)^8 ≤ (i:ℝ)+1 := by exact_mod_cast root_lower i
  change (root i:ℝ)^2 * (3 * (root i:ℝ)^2 / (i+1)) ≤ 3 / (root i:ℝ)^4
  field_simp
  nlinarith

end Pythagorean.Concentration
