import Pythagorean.LawOrthogonal
import Pythagorean.TestCriterion
import Pythagorean.Detection
import Pythagorean.JointConditionalVector

/-!
# Tests measurable in an invariant factor

The family of all integrable, centred, factor-measurable tests is
large enough to include the centred products of bounded translates.
-/

noncomputable section

namespace Pythagorean.Relative.Family

open MeasureTheory Filter Set Spectrum Joint
open scoped InnerProductSpace

variable {ι X Ω : Type} {U : MeasurableSpace Ω} [n : MeasurableSpace Ω]
  [m : MeasurableSpace X] {ρ : Measure Ω} [IsProbabilityMeasure ρ]
  {T : Action ρ} {π : Ω → X} {W : MeasurableSpace X} {w : Family ι} {g : Ω → ℝ}

def probes (ρ : Measure Ω) (U : MeasurableSpace Ω) : Set (Ω → ℝ) :=
  {g | Measurable[U,inferInstance] g ∧ Integrable g ρ ∧ (∫ x, g x ∂ρ) = 0}

theorem test_product (hg : MixingTest T w g) (p q : Param) :
    Integrable (fun x => translates w T g p x * translates w T g q x) ρ := by
  have h₁ (i) := (T.preserves (w.r i)).integrable_comp_of_integrable hg.1
  obtain ⟨L,_,hL⟩ := hg.2.1
  refine (h₁ p).mul_bdd (c := L) (h₁ q).aestronglyMeasurable ?_
  simp only [Real.norm_eq_abs]
  exact (T.preserves _).quasiMeasurePreserving.ae hL

omit m in
theorem separated_product (hs : Separated ρ π (probes ρ U) W) (hi : T.Invariant U)
    (hm : Measurable[U,inferInstance] g) (hg : MixingTest T w g) :
    Uncorrelated ρ π (translates w T g) W := by
  intro p q A ha
  have ht (a) : Measurable[U,inferInstance] (translates w T g a) :=
    hm.comp (show Measurable[U,U] (T.T (w.r a)) from fun _ he => hi _ _ he)
  let f := fun x => translates w T g p x * translates w T g q x
  have hf : Integrable f ρ := test_product hg p q
  have hx : center ρ f ∈ probes ρ U := by
    refine ⟨((ht p).mul (ht q)).sub measurable_const,hf.sub (integrable_const _),?_⟩
    unfold center
    rw [integral_sub hf (integrable_const _),integral_const,probReal_univ,one_smul,sub_self]
  have hz := hs A ha _ hx
  unfold center at hz
  rw [integral_sub hf.integrableOn (integrable_const _),setIntegral_const,smul_eq_mul] at hz
  exact sub_eq_zero.mp hz

theorem centre_bound {A : Set Ω} (ha : MeasurableSet A) :
    ∀ᵐ x ∂ρ, |centre ρ ha x| ≤ 1 := by
  have hl : 0 ≤ ρ.real A := ENNReal.toReal_nonneg
  have hu : ρ.real A ≤ 1 := (measureReal_mono (subset_univ _)).trans_eq probReal_univ
  filter_upwards [centre_apply (μ := ρ) ha] with x hx
  rw [hx,abs_le]
  obtain ⟨h₀,h₁⟩ := indicator_bounds A x
  constructor <;> linarith

theorem separated_event {A : Set Ω} (ha : MeasurableSet A) (hu : U ≤ n)
    (hz : project hu (centre ρ ha) = 0) (hg : g ∈ probes ρ U) :
    (∫ x in A, g x ∂ρ) = 0 := by
  obtain ⟨hm,hg,h₀⟩ := hg
  have hf := (Lp.memLp (centre ρ ha)).integrable fact_one_le_two_ennreal.elim
  have hc : Centered ρ U (⇑(centre ρ ha)) := by
    intro B hb
    rw [← setIntegral_condExp hu hf hb]
    have he := project_apply hu (centre ρ ha)
    rw [hz] at he
    exact integral_eq_zero_of_ae (ae_restrict_of_ae (he.symm.trans (Lp.coeFn_zero ℝ 2 ρ)))
  have hi : Integrable (g * ⇑(centre ρ ha)) ρ := by
    refine hg.mul_bdd (c := 1) (Lp.aestronglyMeasurable _) ?_
    simp only [Real.norm_eq_abs]
    exact centre_bound ha
  have ht := hc.annihilates hu hf hm hi
  have he : (fun x => g x * centre ρ ha x) =ᵐ[ρ] fun x => A.indicator g x - g x * ρ.real A := by
    filter_upwards [centre_apply (μ := ρ) ha] with x hx
    rw [hx,mul_sub]
    by_cases h : x ∈ A <;> simp [h]
  rw [integral_congr_ae he, integral_sub (hg.indicator ha) (hg.mul_const _),
    integral_indicator ha,integral_mul_const,h₀,zero_mul,sub_zero] at ht
  exact ht

end Pythagorean.Relative.Family

