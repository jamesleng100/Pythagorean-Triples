import Pythagorean.Symbol
import Pythagorean.FourierMeasure

/-!
# Spectral representation for the norm of each finite operator sum
-/

noncomputable section

namespace Pythagorean.Spectrum.Unitary

open MeasureTheory Finset
open scoped InnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (S : Unitary V) {v : V}

theorem corr_definite (hv : v ≠ 0) : Definite (S.corr v) :=
  ⟨S.corr_one hv,S.symmetric v,S.positive v⟩

theorem vector_norm (hv : v ≠ 0) (f : Polynomial) :
    ‖f.apply S v‖^2 =
      (∑ i ∈ f.s, ∑ j ∈ f.s, f.a i * f.a j * S.corr v (f.q i/f.q j)) * ‖v‖^2 := by
  have hn : ‖v‖^2 ≠ 0 := by positivity
  rw [← real_inner_self_eq_norm_sq (f.apply S v)]
  simp only [Polynomial.apply,sum_inner,real_inner_smul_left]
  simp only [inner_sum,Finset.mul_sum,real_inner_smul_right,
    S.coefficient,corr,← mul_div_assoc,← Finset.sum_div,div_mul_cancel₀ _ hn,← mul_assoc]

theorem spectral_measure (v : V) :
    ∃ μ : ProbabilityMeasure Ω, ∀ f : Polynomial,
      ‖f.apply S v‖^2 = (∫ ω, ‖f.symbol ω‖^2 ∂μ) * ‖v‖^2 := by
  by_cases hv : v = 0
  · subst v
    exact ⟨⟨haar,inferInstance⟩,fun f => by simp [Polynomial.apply]⟩
  obtain ⟨μ,hμ⟩ := (S.corr_definite hv).representation
  refine ⟨μ,fun f => ?_⟩
  rw [S.vector_norm hv]
  have hi (i j) : Integrable (fun ω => f.a i * f.a j * (value (f.q i/f.q j) ω).re)
      (μ : Measure Ω) :=
    (continuous_const.mul (Complex.continuous_re.comp (continuous_value _))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  simp_rw [Polynomial.symbol_sq]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j))]
  apply congrArg (fun x => x * ‖v‖^2)
  refine sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => hi i j)]
  simp only [integral_const_mul,hμ]

end Pythagorean.Spectrum.Unitary
