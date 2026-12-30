import Pythagorean.Invariant

/-!
# Choosing an ergodic invariant measure

Embed the compact set of invariant probabilities into the product of real
lines indexed by bounded continuous functions. An extreme point in this
product cannot be split by an invariant event. This avoids a general
ergodic decomposition theorem in the application to colourings.
-/

noncomputable section

namespace Pythagorean.Invariant

open MeasureTheory Set
open scoped ENNReal BoundedContinuousFunction

variable {X : Type*} [MeasurableSpace X]

/-- Ergodicity for the whole family, allowing invariance modulo null sets. -/
def JointlyErgodic {ι : Type*} (T : ι → X → X) (μ : Measure X) : Prop :=
  ∀ A : Set X, MeasurableSet A → (∀ i, T i ⁻¹' A =ᵐ[(μ : Measure X)] A) →
    μ A = 0 ∨ μ Aᶜ = 0

def condition (μ : ProbabilityMeasure X) (A : Set X) (h : (μ : Measure X) A ≠ 0) :
    ProbabilityMeasure X :=
  ⟨((μ : Measure X) A)⁻¹ • (μ : Measure X).restrict A, by
    constructor
    rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
    exact ENNReal.inv_mul_cancel h (measure_ne_top _ _)⟩

theorem condition_preserves {f : X → X} {μ : ProbabilityMeasure X}
    (hf : MeasurePreserving f (μ : Measure X) μ) {A : Set X} (hA : MeasurableSet A)
    (hinv : f ⁻¹' A =ᵐ[(μ : Measure X)] A) (h : (μ : Measure X) A ≠ 0) :
    MeasurePreserving f (condition μ A h : Measure X) (condition μ A h) := by
  refine ⟨hf.measurable, ?_⟩
  change (_ • (μ : Measure X).restrict A : Measure X).map f = _
  have e : ((μ : Measure X).restrict A).map f = (μ : Measure X).restrict A := by
    rw [← Measure.restrict_congr_set hinv, ← Measure.restrict_map hf.measurable hA,
      hf.map_eq, Measure.restrict_congr_set hinv]
  rw [Measure.map_smul, e]
  rfl

variable [TopologicalSpace X] [BorelSpace X]

def coordinates (μ : ProbabilityMeasure X) : (X →ᵇ ℝ) → ℝ := fun g => test g μ

theorem coordinates_continuous : Continuous (coordinates (X := X)) :=
  continuous_pi fun g => ProbabilityMeasure.continuous_integral_boundedContinuousFunction g

omit [BorelSpace X] in
theorem scaled_condition (μ : ProbabilityMeasure X) (A : Set X)
    (h : (μ : Measure X) A ≠ 0) (g : X →ᵇ ℝ) :
    (μ : Measure X).real A * coordinates (condition μ A h) g = ∫ x in A, g x ∂μ := by
  change ((μ : Measure X) A).toReal * (∫ x, g x ∂(((μ : Measure X) A)⁻¹ •
    (μ : Measure X).restrict A)) = _
  rw [integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv, ← mul_assoc,
    mul_inv_cancel₀ (ENNReal.toReal_pos h (measure_ne_top _ _)).ne', one_mul]

theorem split_coordinates (μ : ProbabilityMeasure X) {A : Set X} (hA : MeasurableSet A)
    (ha : (μ : Measure X) A ≠ 0) (hb : (μ : Measure X) Aᶜ ≠ 0) :
    coordinates μ ∈ openSegment ℝ (coordinates (condition μ A ha))
      (coordinates (condition μ Aᶜ hb)) := by
  refine ⟨(μ : Measure X).real A, (μ : Measure X).real Aᶜ,
    ENNReal.toReal_pos ha (measure_ne_top _ _), ENNReal.toReal_pos hb (measure_ne_top _ _), ?_, ?_⟩
  · unfold Measure.real
    rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
      measure_add_measure_compl hA, measure_univ, ENNReal.toReal_one]
  · funext g
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, scaled_condition]
    have hg : Integrable (fun x => g x) (μ : Measure X) :=
      BoundedContinuousFunction.integrable _ g
    exact integral_add_compl hA hg

variable [HasOuterApproxClosed X]

theorem coordinates_injective : Function.Injective (coordinates (X := X)) := by
  intro μ ν h
  apply ProbabilityMeasure.toMeasure_injective
  have e : μ.toFiniteMeasure = ν.toFiniteMeasure :=
    FiniteMeasure.ext_of_forall_integral_eq fun g => congrFun h g
  exact congrArg (fun m : FiniteMeasure X => (m : Measure X)) e

variable [T2Space X] [CompactSpace X]

/-- No ergodicity of an individual generator is required. -/
theorem exists_ergodic_invariant {ι : Type*} [Nonempty X] (T : ι → X → X)
    (hc : ∀ i, Continuous (T i)) (hcomm : ∀ i j, Function.Commute (T i) (T j)) :
    ∃ μ : ProbabilityMeasure X, (∀ i, MeasurePreserving (T i) (μ : Measure X) μ) ∧
      JointlyErgodic T μ := by
  let K := {μ : ProbabilityMeasure X | ∀ i, MeasurePreserving (T i) (μ : Measure X) μ}
  have he : K = ⋂ i, {μ : ProbabilityMeasure X | push (hc i) μ = μ} := by
    ext μ
    constructor
    · intro hμ
      exact mem_iInter.mpr fun i => ProbabilityMeasure.toMeasure_injective (hμ i).map_eq
    · intro hμ i
      refine ⟨(hc i).measurable, ?_⟩
      exact congrArg (fun ν : ProbabilityMeasure X => (ν : Measure X))
        (show push (hc i) μ = μ from mem_iInter.mp hμ i)
  have hK : IsClosed K := by
    rw [he]
    exact isClosed_iInter fun i =>
      isClosed_eq (ProbabilityMeasure.continuous_map (hc i)) continuous_id
  have hne : K.Nonempty := exists_common_invariant T hc hcomm
  obtain ⟨v,hv⟩ := (hK.isCompact.image coordinates_continuous).extremePoints_nonempty
    (hne.image coordinates)
  obtain ⟨⟨μ,hμ,rfl⟩,hex⟩ := mem_extremePoints_iff_left.mp hv
  refine ⟨μ,hμ,?_⟩
  intro A hA hInv
  by_contra! h
  have hA' (i : ι) : T i ⁻¹' Aᶜ =ᵐ[(μ : Measure X)] Aᶜ := by
    filter_upwards [hInv i] with x hx
    exact congrArg Not hx
  have ha : condition μ A h.1 ∈ K :=
    fun i => condition_preserves (hμ i) hA (hInv i) h.1
  have hb : condition μ Aᶜ h.2 ∈ K :=
    fun i => condition_preserves (hμ i) hA.compl (hA' i) h.2
  have e : condition μ A h.1 = μ := coordinates_injective
    (hex _ (mem_image_of_mem coordinates ha) _ (mem_image_of_mem coordinates hb)
      (split_coordinates μ hA h.1 h.2))
  apply h.2
  conv_lhs => rw [← e]
  change (_ • (μ : Measure X).restrict A : Measure X) Aᶜ = _
  rw [Measure.smul_apply, Measure.restrict_apply hA.compl]
  simp

end Pythagorean.Invariant

