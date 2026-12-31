import Pythagorean.RemovalStone
import Pythagorean.FiniteMean

/-!
# Limit laws of finite samples

Weak convergence against clopen indicators gives the frequency of
every internal event, even when the Stone space has no countable base.
-/

noncomputable section

namespace Pythagorean.Removal

open Set Filter MeasureTheory Concentration
open scoped Topology ENNReal BoundedContinuousFunction Classical

variable {X Y : Type} [Fintype Y] [Nonempty Y]

def empirical (i : Y → X) : ProbabilityMeasure (Ultrafilter X) :=
  ⟨(Fintype.card Y : ℝ≥0∞)⁻¹ • Measure.sum (fun y => Measure.dirac (pure (i y))),by
    constructor
    rw [Measure.smul_apply,Measure.sum_apply _ MeasurableSet.univ,tsum_fintype]
    simp only [measure_univ,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,smul_eq_mul]
    exact ENNReal.inv_mul_cancel (by positivity) (by finiteness)⟩

theorem empirical_mass (i : Y → X) (A : Set X) :
    (empirical i : Measure (Ultrafilter X)).real (stone A) = avg (fun y => flag (i y ∈ A)) := by
  let p := fun y => (pure (i y) : Ultrafilter X)
  have he (y : Y) : Measure.dirac (p y) (stone A) = if i y ∈ A then 1 else 0 := by
    rw [Measure.dirac_apply' _ (stone_measurable A)]
    simp only [indicator,p,stone_pure,Pi.one_apply]
  change ((Fintype.card Y : ℝ≥0∞)⁻¹ • Measure.sum (fun y => Measure.dirac (p y))).real _ = _
  rw [Measure.real,Measure.smul_apply,Measure.sum_apply _ (stone_measurable A),
    tsum_fintype,smul_eq_mul,ENNReal.toReal_mul,ENNReal.toReal_inv,ENNReal.toReal_natCast]
  simp_rw [he]
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one,ENNReal.toReal_natCast,
    avg_flag,div_eq_mul_inv,mul_comm]

theorem stone_tendsto {P : Ultrafilter ℕ} {u : ℕ → ProbabilityMeasure (Ultrafilter X)}
    {μ : ProbabilityMeasure (Ultrafilter X)} (h : Tendsto u P (𝓝 μ)) (A : Set X) :
    Tendsto (fun n => (u n : Measure _).real (stone A)) P
      (𝓝 ((μ : Measure _).real (stone A))) := by
  let f : Ultrafilter X →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact
    ⟨(stone A).indicator (fun _ => 1),(stone_clopen A).continuous_indicator continuous_const⟩
  have he (ν : ProbabilityMeasure (Ultrafilter X)) :
      (∫ x, f x ∂(ν : Measure _)) = (ν : Measure _).real (stone A) := by
    change (∫ x, (stone A).indicator (fun _ => (1 : ℝ)) x ∂(ν : Measure _)) = _
    rw [integral_indicator (stone_measurable A),setIntegral_const,smul_eq_mul,mul_one]
  rw [← he μ]
  exact (((ProbabilityMeasure.continuous_integral_boundedContinuousFunction f).tendsto μ).comp
    h).congr' (Eventually.of_forall fun n => he (u n))

variable {Z : ℕ → Type} [∀ n, Fintype (Z n)]

def Law (P : Ultrafilter ℕ) (i : ∀ n, Z n → X) (μ : Measure (Ultrafilter X)) :=
  ∀ A : Set X, Tendsto (fun n => avg (fun y => flag (i n y ∈ A))) P (𝓝 (μ.real (stone A)))

theorem exists_limit [∀ n, Nonempty (Z n)] (P : Ultrafilter ℕ) (i : ∀ n, Z n → X) :
    ∃ μ : ProbabilityMeasure (Ultrafilter X), Law P i μ := by
  obtain ⟨μ,_,hm⟩ := isCompact_univ.ultrafilter_le_nhds (P.map fun n => empirical (i n)) (by simp)
  have hh : Tendsto (fun n => empirical (i n)) P (𝓝 μ) := hm
  exact ⟨μ,fun A => (stone_tendsto hh A).congr'
    (Eventually.of_forall fun n => empirical_mass (i n) A)⟩

end Pythagorean.Removal

