import Pythagorean.SignalPrime
import Pythagorean.SignalEnergy

/-!
# The exceptional primes have finite reciprocal sum
-/

noncomputable section

namespace Pythagorean.Signal.Data

open Filter Finset PrimeScale Concentration
open scoped Topology

variable {ι : Type} (d : Signal.Data ι) (t : ℝ)

theorem bessel (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p ∧ p ∉ d.bad) :
    ∑ p ∈ s, ‖d.deviation t p‖^2 * (1/(p:ℝ)) ≤ 2 := by
  have h (L : ℂ →L[ℝ] ℝ) (hl : ∀ z, |L z| ≤ ‖z‖) :
      ∑ p ∈ s, L (d.deviation t p)^2 * (1/(p:ℝ)) ≤ 1 :=
    scalar_bessel (d.pos t) (d.large t) s (fun p hp => (hs p hp).1)
      (fun i n => L (d.v i n)) (fun i n => (hl _).trans (d.small i n))
      (fun p => L (d.deviation t p)) (fun p hp =>
        d.deviation_limit t L (hs p hp).1 (hs p hp).2)
  have hh := add_le_add (h Complex.reCLM Complex.abs_re_le_norm)
    (h Complex.imCLM Complex.abs_im_le_norm)
  simp only [Complex.sq_norm,Complex.normSq_apply,add_mul,sum_add_distrib]
  simpa only [Complex.reCLM_apply,Complex.imCLM_apply,sq,one_add_one_eq_two] using hh

def exceptional (τ : ℝ) : Set ℕ := d.bad ∪ {p | p ∉ d.bad ∧ τ ≤ ‖d.deviation t p‖}

theorem sparse_deviation {τ : ℝ} (ht : 0 < τ) : Sparse (d.exceptional t τ) := by
  refine d.sparse.union (Sparse.of_bound (M := 2/τ^2) ?_)
  intro s hs
  rw [le_div_iff₀' (by positivity),mul_sum]
  refine le_trans (sum_le_sum fun p hp => ?_)
    (d.bessel t s fun p hp => ⟨(hs p hp).1,(hs p hp).2.1⟩)
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht.le (hs p hp).2.2 2) (by positivity)

theorem good {τ : ℝ} {p : ℕ} (h : p ∉ d.exceptional t τ) :
    ‖d.deviation t p‖ < τ := by
  by_contra! he
  exact h (Or.inr ⟨fun hp => h (Or.inl hp),he⟩)

end Pythagorean.Signal.Data

