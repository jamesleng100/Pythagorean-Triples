import Pythagorean.LineMixing

/-!
# Bounded coefficients in front of a transported real pair
-/

noncomputable section

namespace Pythagorean.Lines

open Filter MeasureTheory Joint Relative RelativeSquare Successive Sieve
open scoped Topology ComplexConjugate

variable {X : Type} {U : MeasurableSpace X} [m : MeasurableSpace X]
  {μ : Measure X} [IsProbabilityMeasure μ] {T : Action μ}
  {f g : X → ℝ}

structure Bounded (U : MeasurableSpace X) (f : X → ℝ) : Prop where
  meas : Measurable[U,inferInstance] f
  bound : ∀ x, |f x| ≤ 1

theorem Bounded.mono (hf : Bounded U f) (hu : U ≤ m) : Bounded m f :=
  ⟨hf.meas.mono hu le_rfl,hf.bound⟩

theorem Bounded.mul (hf : Bounded m f) (hg : Bounded m g) :
    Bounded m (fun x => f x * g x) :=
  ⟨hf.meas.mul hg.meas,fun x => by
    rw [abs_mul]
    exact mul_le_one₀ (hf.bound x) (abs_nonneg _) (hg.bound x)⟩

theorem Bounded.integrable (hf : Bounded m f) : Integrable f μ :=
  (integrable_const (1:ℝ)).mono' hf.meas.aestronglyMeasurable
    (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hf.bound x)

theorem Bounded.rep (hf : Bounded m f) : ∃ b : Test μ, ⇑b.v =ᵐ[μ] f :=
  bounded_rep hf.integrable ⟨1,Eventually.of_forall hf.bound⟩

theorem varying_coefficient [StandardBorelSpace X] (hs : Cube.Structure)
    (hc : Family.ClosedFactor T secondFamily U)
    {i j : Position} (hij : i ≠ j) (hf : Bounded m f) (hg : Bounded m g)
    (hz : Centered μ U f) {w : Param → X → ℝ} (hw : ∀ p, Bounded U (w p)) :
    Tendsto (fun k => (weights k).mean fun p =>
      ∫ x, w p x * (f (T.T (i.quot j p) x) * g x) ∂μ) five (𝓝 0) := by
  obtain ⟨b,hb⟩ := hf.rep (μ := μ)
  obtain ⟨c,he⟩ := hg.rep (μ := μ)
  have hv : Centered μ U (⇑b.v) := fun A ha =>
    (integral_congr_ae (ae_restrict_of_ae hb)).trans (hz A ha)
  refine squeeze_zero_norm (fun k => ?_) (mix_limit T hc.1 b c hs hc hv hij)
  rw [Real.norm_eq_abs]
  refine ((weights k).abs_mean _).trans ((weights k).mean_mono fun p => ?_)
  refine le_trans (le_of_eq ?_) (pair_bound T hc.1 b c _ (hw p).meas (hw p).bound)
  apply congrArg abs
  apply integral_congr_ae
  filter_upwards [b.act_apply T (i.quot j p),
    (T.preserves (i.quot j p)).quasiMeasurePreserving.ae hb,he] with x h₁ h₂ h₃
  rw [h₁,Function.comp_apply,h₂,h₃]

theorem complex_pair_formula (c z w : ℂ) :
    (c * (z * conj w)).re =
      c.re * (z.re * w.re) + c.re * (z.im * w.im) +
      c.im * (z.re * w.im) - c.im * (z.im * w.re) := by
  simp only [Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im]
  ring

end Pythagorean.Lines

