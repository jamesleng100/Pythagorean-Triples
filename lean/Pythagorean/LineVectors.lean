import Pythagorean.LinePhase
import Pythagorean.WeakTesting

/-!
# Bounded complex representatives and countable decompositions
-/

noncomputable section

namespace Pythagorean.Lines

open Filter MeasureTheory Set
open scoped Topology InnerProductSpace ComplexConjugate

variable {Y : Type} {U : MeasurableSpace Y} [m : MeasurableSpace Y]
  {μ : Measure Y} {f g : Y → ℂ}

structure Disk (U : MeasurableSpace Y) (f : Y → ℂ) : Prop where
  meas : Measurable[U,inferInstance] f
  bound : ∀ y, ‖f y‖ ≤ 1

theorem Disk.mono (hf : Disk U f) (hu : U ≤ m) : Disk m f :=
  ⟨hf.meas.mono hu le_rfl,hf.bound⟩

theorem Disk.mul (hf : Disk m f) (hg : Disk m g) : Disk m (fun y => f y * g y) :=
  ⟨hf.meas.mul hg.meas,fun y => by
    rw [norm_mul]
    exact mul_le_one₀ (hf.bound y) (norm_nonneg _) (hg.bound y)⟩

theorem Disk.star (hf : Disk m f) : Disk m (fun y => conj (f y)) :=
  ⟨Complex.continuous_conj.measurable.comp hf.meas,fun y => by simp [hf.bound y]⟩

theorem Disk.cut {E : Set Y} (hf : Disk m f) (he : MeasurableSet E) :
    Disk m (E.indicator f) := by
  refine ⟨hf.meas.indicator he,fun y => ?_⟩
  by_cases hy : y ∈ E
  · rw [indicator_of_mem hy]
    exact hf.bound y
  simp [hy]

theorem disk_circle {F : Y → Circle} (hf : Measurable F) :
    Disk m (fun y => (F y:ℂ)) :=
  ⟨(show Continuous (fun z : Circle => (z:ℂ)) from continuous_subtype_val).measurable.comp hf,
    fun y => (Circle.norm_coe _).le⟩

theorem Disk.re (hf : Disk m f) : Bounded m (fun y => (f y).re) :=
  ⟨Complex.continuous_re.measurable.comp hf.meas,fun y =>
    (Complex.abs_re_le_norm _).trans (hf.bound y)⟩

theorem Disk.im (hf : Disk m f) : Bounded m (fun y => (f y).im) :=
  ⟨Complex.continuous_im.measurable.comp hf.meas,fun y =>
    (Complex.abs_im_le_norm _).trans (hf.bound y)⟩

theorem Disk.rep [IsProbabilityMeasure μ] (hf : Disk m f) :
    ∃ v : Lp ℂ 2 μ, ⇑v =ᵐ[μ] f ∧ ‖v‖ ≤ 1 := by
  have ha : MemLp f 2 μ := MemLp.of_bound hf.meas.aestronglyMeasurable 1
    (Eventually.of_forall hf.bound)
  let v := ha.toLp f
  refine ⟨v,ha.coeFn_toLp,le_of_sq_le_sq ?_ zero_le_one⟩
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  refine (integral_mono_ae (L2.integrable_inner (𝕜 := ℝ) v v)
    (integrable_const ((1:ℝ)^2)) ?_).trans_eq ?_
  · filter_upwards [ha.coeFn_toLp] with y hy
    change ⟪v y,v y⟫_ℝ ≤ (1:ℝ)^2
    rw [real_inner_self_eq_norm_sq,show v y = f y from hy]
    exact pow_le_pow_left₀ (norm_nonneg _) (hf.bound y) 2
  rw [integral_const,probReal_univ,one_smul]

theorem fibre_zero {A : Type} [Countable A] [a : MeasurableSpace A]
    [MeasurableSingletonClass A] {d : Y → A} (hu : U ≤ m) (hd : Measurable[U,a] d)
    {r : Y → ℝ} (hi : Integrable r μ)
    (hz : ∀ z, (∫ y in {y | d y = z}, r y ∂μ) = 0) : (∫ y, r y ∂μ) = 0 := by
  let E := fun z => {y | d y = z}
  have hm (z) : MeasurableSet[U] (E z) := hd (measurableSet_singleton _)
  have he : ⋃ z, E z = univ := by ext; simp [E]
  have hdisj : Pairwise (Function.onFun Disjoint E) := by
    intro i j hij
    exact disjoint_left.mpr fun _ h₁ h₂ => hij (h₁.symm.trans h₂)
  rw [← setIntegral_univ,← he,integral_iUnion (fun i => hu _ (hm i)) hdisj hi.integrableOn]
  exact (tsum_congr hz).trans (by simp)

end Pythagorean.Lines

