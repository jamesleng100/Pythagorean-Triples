import Pythagorean.MomentCompact
import Pythagorean.KernelFourier

/-!
# Spectral measures on the character group of the positive rationals
-/

noncomputable section

namespace Pythagorean.Spectrum

open MeasureTheory Set Filter
open scoped ENNReal

variable {c : D → ℝ} {F : Finset D}

theorem Definite.density_one (h : Definite c) (hF : 0 < F.card) :
    (∫ ω, density c F ω ∂haar) = 1 := by
  have hh := h.density_integral F 1
  simp only [value_one,Complex.real_smul,mul_one,integral_complex_ofReal,
    coefficient_one hF,h.one,Complex.ofReal_one] at hh
  exact_mod_cast hh

theorem Definite.kernel_measure (h : Definite c) (hF : 0 < F.card) :
    ∃ μ : ProbabilityMeasure Ω,
      ∀ q, (∫ ω, (value q ω).re ∂μ) = coefficient F q * c q := by
  let f := fun ω => ENNReal.ofReal (density c F ω)
  have hf : Measurable f := (continuous_density c F).measurable.ennreal_ofReal
  have hi : Integrable (density c F) haar :=
    (continuous_density c F).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let μ := haar.withDensity f
  have : IsProbabilityMeasure μ := by
    constructor
    unfold μ f
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall (h.positive_density F)),
      h.density_one hF,ENNReal.ofReal_one]
  refine ⟨⟨μ,inferInstance⟩,?_⟩
  intro q
  have hg : Integrable (value q) μ :=
    (continuous_value q).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have he : (∫ ω, value q ω ∂μ) = ((coefficient F q * c q:ℝ):ℂ) := by
    rw [integral_withDensity_eq_integral_toReal_smul hf
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simp only [f,ENNReal.toReal_ofReal (h.positive_density F _),h.density_integral]
  exact (integral_re hg).trans (congrArg Complex.re he)

theorem Definite.representation (h : Definite c) :
    ∃ μ : ProbabilityMeasure Ω, ∀ q, (∫ ω, (value q ω).re ∂μ) = c q := by
  let _ : TopologicalSpace.MetrizableSpace Ω :=
    TopologicalSpace.MetrizableSpace.subtype (frequencies : Set (D → Circle))
  apply exact_moments (fun q ω => (value q ω).re) (fun q => Complex.continuous_re.comp (continuous_value q))
  intro s ε hε
  obtain ⟨F,hF,hf⟩ := overlap_approx s ε hε
  obtain ⟨μ,hμ⟩ := h.kernel_measure hF
  refine ⟨μ,?_⟩
  intro q hq
  rw [hμ,← sub_one_mul,abs_mul]
  exact (mul_le_mul (hf q hq) (h.corr_bound q) (abs_nonneg _) hε.le).trans_eq (mul_one _)

end Pythagorean.Spectrum
