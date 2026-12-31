import Pythagorean.ScalePrime
import Pythagorean.PrimeGap

/-!
# The prime Bessel bound is uniform in the labels being tested
-/

noncomputable section

namespace Pythagorean.PrimeScale.Data

open Filter Real Finset Concentration
open scoped Topology

variable {ι G : Type} [CommGroup G] (d : Data ι G)

theorem scale_bessel (t : ℝ) (v : ℕ → ι → G) (s : Finset ℕ)
    (hs : ∀ p ∈ s, Nat.Prime p) :
    ∑ p ∈ s, (d.deviation t p (v p))^2 * (1/(p:ℝ)) ≤ 1 := by
  let c := fun p => d.deviation t p (v p)
  have hl := (tendsto_finsetSum s (fun p hp =>
    (d.deviation_limit t (v p) (hs p hp)).const_mul (c p))).const_mul 2
  have hr := (one_limit.comp (d.large t)).add (tendsto_finsetSum s fun p hp =>
    tendsto_finsetSum s fun q hq => d.cross_limit t v c (hs p hp) (hs q hq))
  have hh := le_of_tendsto_of_tendsto hl hr (Eventually.of_forall fun i =>
    energy_mean (d.pos t i) s (fun p => v p i) (d.label i) c)
  have hu (p) (hp : p ∈ s) :
      (∑ q ∈ s, if p = q then c p * c p * variance p else 0) ≤
        c p * (1/(p:ℝ) * c p) := by
    rw [sum_eq_single_of_mem p hp (fun q _ h => if_neg (Ne.symm h)),if_pos rfl]
    unfold variance
    nlinarith [sq_nonneg (c p * (1/(p:ℝ)))]
  have he (p : ℕ) : c p * (1/(p:ℝ) * c p) = (d.deviation t p (v p))^2 * (1/(p:ℝ)) := by
    unfold c
    ring
  have hu' := sum_le_sum hu
  change 2 * (∑ p ∈ s, c p * (1/(p:ℝ) * c p)) ≤ _ at hh
  simp only [he] at hu' hh
  linarith

def bad (t τ : ℝ) := {p | ∃ v, τ ≤ |d.deviation t p v|}

theorem sparse_deviation (t : ℝ) {τ : ℝ} (ht : 0 < τ) : Sparse (d.bad t τ) := by
  classical
  apply Sparse.of_bound (M := 1/τ^2)
  intro s hs
  have hh (p : ℕ) : ∃ v, p ∈ s → τ ≤ |d.deviation t p v| := by
    by_cases hp : p ∈ s
    · obtain ⟨v,hv⟩ := (hs p hp).2
      exact ⟨v,fun _ => hv⟩
    exact ⟨1,fun h => (hp h).elim⟩
  choose v hv using hh
  rw [le_div_iff₀' (by positivity),mul_sum]
  refine le_trans (sum_le_sum fun p hp => ?_) (d.scale_bessel t v s (fun p hp => (hs p hp).1))
  exact mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ ht.le (hv p hp) 2).trans_eq (sq_abs _))
    (by positivity)

end Pythagorean.PrimeScale.Data

