import Pythagorean.HKFourier

/-!
# The U² inverse bound with no choice of square roots
-/

noncomputable section

namespace Pythagorean.Cube

open Filter Finset
open scoped ComplexConjugate

namespace Fejer

variable {M : ℕ} [Fact M.Prime]

open Sieve Concentration

theorem energy (f : ZMod M → ℂ) :
    ∑ a, ‖fourier f a‖^2 = avg (fun x => ‖f x‖^2) := by
  have hh := congrArg Complex.re (fourier_sum (corr f))
  simpa only [Complex.re_sum,fourier_corr,Complex.ofReal_re,corr,re_mean,diff,
    add_zero,Complex.mul_conj,Complex.normSq_eq_norm_sq] using hh

theorem fourth (f : ZMod M → ℂ) :
    ∑ a, (‖fourier f a‖^2)^2 = moment 1 f := by
  have h := energy (corr f)
  simp only [fourier_corr,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)] at h
  exact h

theorem large_frequency {f : ZMod M → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) :
    ∃ a, moment 1 f ≤ ‖fourier f a‖^2 := by
  obtain ⟨a,_,ha⟩ := exists_max_image univ (fun a => ‖fourier f a‖^2) univ_nonempty
  refine ⟨a,?_⟩
  rw [← fourth]
  have hh (t : ZMod M) (ht : t ∈ univ) :
      (‖fourier f t‖^2)^2 ≤ ‖fourier f a‖^2 * ‖fourier f t‖^2 := by
    rw [sq (‖fourier f t‖^2)]
    exact mul_le_mul_of_nonneg_right (ha t ht) (sq_nonneg _)
  refine (sum_le_sum hh).trans ?_
  rw [← mul_sum,energy]
  exact mul_le_of_le_one_right (sq_nonneg _) (avg_le fun t =>
    pow_le_one₀ (norm_nonneg _) (hf t))

end Fejer
end Pythagorean.Cube
