import Pythagorean.ComplexMean
import Pythagorean.PrimeBlocks
import Pythagorean.ReverseFatou

/-!
# Cancellation at one discrepant prime beyond the first block

The prime may depend on the outer cutoff R. All limits in K, Y
and N are taken while that prime is kept fixed.
-/

noncomputable section

namespace Pythagorean.Sieve

open Filter Finset Successive
open scoped Topology Classical

namespace Scales

variable (s : Scales) (δ : ℕ → Circle)

abbrev LocalDraw (p : AtPrime s.Y) :=
  Fin (s.width p) × (ZMod (power p))ˣ

def contribution (p : AtPrime s.Y) (a : s.LocalDraw p) : Circle :=
  if s.R < p.val ∧ p.val ≤ s.K then δ p.val ^ (s.width p + 1 + a.1.val) else 1

def middle (d : s.Draw) : ℂ := ∏ p : AtPrime s.Y, (s.contribution δ p (d p) : ℂ)

theorem middle_mean_bound (p : AtPrime s.Y) (hl : s.R < p.val)
    (hu : p.val ≤ s.K) (hp : δ p.val ≠ 1) :
    ‖cmean (s.middle δ)‖ ≤ 2 / ‖(δ p.val : ℂ) - 1‖ / s.K := by
  refine (mean_bound_factor (A := s.LocalDraw) (s.contribution δ) p).trans ?_
  rw [mean_prod]
  simp only [contribution,if_pos (And.intro hl hu),mean_const]
  have h := mean_geom (n := s.width p) (δ p.val) hp (s.width p+1)
  refine h.trans_eq ?_
  rw [show s.width p = s.K by simp [width,hl.not_ge]]

end Scales

def ManyDiscrepancies (δ : ℕ → Circle) : Prop :=
  ∀ R : ℕ, ∃ p : ℕ, p.Prime ∧ R < p ∧ δ p ≠ 1

theorem middle_mean_zero {δ : ℕ → Circle} (h : ManyDiscrepancies δ) :
    Tendsto (fun i : Five => cmean ((levels i.2.1 i.2.2.1 i.2.2.2.1).middle δ)) five (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  apply eventually_curry_iff.mpr
  filter_upwards with l
  apply eventually_curry_iff.mpr
  filter_upwards with r
  obtain ⟨p,hp,hr,hδ⟩ := h (r+7)
  let D := 2 / ‖(δ p:ℂ)-1‖
  obtain ⟨M,hM⟩ := exists_nat_gt (D / ε)
  apply eventually_curry_iff.mpr
  filter_upwards [eventually_ge_atTop p,eventually_ge_atTop M] with k hk hk'
  filter_upwards with t
  let s := levels r k t.1
  have hpK : p ≤ s.K := hk.trans (Nat.le_add_left _ _)
  have hpY : p ≤ s.Y := hpK.trans s.high.le
  have hkM : M ≤ s.K := hk'.trans (Nat.le_add_left _ _)
  have hk0 : 0 < s.K := hp.pos.trans_le hpK
  rw [dist_zero_right]
  refine lt_of_le_of_lt (s.middle_mean_bound δ (place hp hpY) hr hpK hδ) ?_
  change D / (s.K:ℝ) < ε
  rw [div_lt_iff₀ (by positivity),mul_comm]
  exact (div_lt_iff₀ hε).mp (hM.trans_le (Nat.cast_le.mpr hkM))

end Pythagorean.Sieve
