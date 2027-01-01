import Pythagorean.TwistedAction
import Pythagorean.StrongAverage
import Pythagorean.ReverseFatou

/-!
# Integrating squared norms of twists gives mean squared pair correlations
-/

noncomputable section

namespace Pythagorean.Spectrum.Unitary

open MeasureTheory Filter Successive Twisted Polynomial
open scoped Topology InnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (S : Unitary V) (r : Param → D) (v : V)

def moment (w : Weights) (ω : Ω) :=
  w.mean fun p => w.mean fun q =>
    (value (r p / r q) ω).re * ⟪S.T (r p) v,S.T (r q) v⟫_ℝ

theorem continuous_moment (w : Weights) : Continuous (S.moment r v w) := by
  unfold moment Weights.mean
  refine continuous_finsetSum _ fun p _ => continuous_const.mul ?_
  refine continuous_finsetSum _ fun q _ => continuous_const.mul ?_
  exact (Complex.continuous_re.comp (continuous_value _)).mul continuous_const

theorem twisted_energy (w : Weights) (ω : Ω) :
    S.moment r v w ω = ‖(S.twist (phase ω)).avg w r (embed v)‖^2 := by
  let T := S.twist (phase ω)
  rw [← real_inner_self_eq_norm_sq,inner_avg]
  refine w.mean_congr fun p _ => ?_
  rw [real_inner_comm,inner_avg]
  refine w.mean_congr fun q _ => ?_
  rw [real_inner_comm (T.T _ _),S.twist_coefficient]
  rfl

theorem energy_integral {μ : ProbabilityMeasure Ω}
    (hμ : ∀ q, (∫ ω, (value q ω).re ∂μ) = S.corr v q) (hv : v ≠ 0) (w : Weights) :
    ‖v‖^2 * (∫ ω, S.moment r v w ω ∂μ) =
      w.mean (fun p => w.mean fun q => ⟪S.T (r p) v,S.T (r q) v⟫_ℝ ^ 2) := by
  let g (p q : Param) (ω : Ω) :=
    (value (r p/r q) ω).re * ⟪S.T (r p) v,S.T (r q) v⟫_ℝ
  have hi (p q) : Integrable (g p q) (μ : Measure Ω) :=
    ((Complex.continuous_re.comp (continuous_value _)).mul continuous_const).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  unfold moment
  rw [w.integral_mean (fun p => w.integrable_mean (hi p)),← w.mean_mul]
  refine w.mean_congr fun p _ => ?_
  rw [w.integral_mean (hi p),← w.mean_mul]
  refine w.mean_congr fun q _ => ?_
  unfold g
  rw [integral_mul_const,hμ,corr,S.coefficient,← mul_assoc,mul_div_cancel₀ _ (by positivity),sq]

variable {ι : Type} {w : ι → Weights} {F : Filter ι}

def DiffuseAlong (S : Unitary V) (w : ι → Weights) (F : Filter ι) (r : Param → D)
    (v : V) : Prop :=
  ∀ γ : D →* Circle, Tendsto (fun i => (S.twist γ).avg (w i) r (embed v)) F (𝓝 0)

variable {S r v}

theorem DiffuseAlong.squares (h : S.DiffuseAlong w F r v) (hf : Fatou F) :
    Tendsto (fun i => (w i).mean fun p => (w i).mean fun q =>
      ⟪S.T (r p) v,S.T (r q) v⟫_ℝ ^ 2) F (𝓝 0) := by
  by_cases hv : v = 0
  · subst v
    simp only [map_zero,inner_zero_left,zero_pow (by decide : (2:ℕ) ≠ 0),Weights.mean_const]
    exact tendsto_const_nhds
  obtain ⟨μ,hμ⟩ := (S.corr_definite hv).representation
  let f (i : ι) := S.moment r v (w i)
  have hm (i) : Measurable (f i) := (S.continuous_moment r v (w i)).measurable
  have hn (i ω) : 0 ≤ f i ω := by rw [show f i ω = _ from S.twisted_energy r v _ ω]; positivity
  have hu (i ω) : |f i ω| ≤ ‖embed v‖^2 := by
    rw [abs_of_nonneg (hn i ω),show f i ω = _ from S.twisted_energy r v _ ω]
    exact pow_le_pow_left₀ (norm_nonneg _) (bound _ _ _ _) 2
  have ht (ω) : Tendsto (fun i => f i ω) F (𝓝 0) := by
    simp only [f,twisted_energy]
    simpa only [norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0)] using ((h (phase ω)).norm.pow 2)
  have hh := (hf.dominated (μ := (μ : Measure Ω)) hm hu hn ht).const_mul (‖v‖^2)
  rw [mul_zero] at hh
  exact hh.congr' (Eventually.of_forall fun i => S.energy_integral r v hμ hv (w i))

theorem DiffuseAlong.decay (h : S.DiffuseAlong w F r v) (hf : Fatou F) :
    Tendsto (fun i => (w i).mean fun p => (w i).mean fun q =>
      |⟪S.T (r p) v,S.T (r q) v⟫_ℝ|) F (𝓝 0) := by
  apply tendsto_sq_norm_zero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h.squares hf)
    (fun i => sq_nonneg _) fun i => ?_
  rw [Real.norm_eq_abs,sq_abs]
  refine ((w i).square_mean_le _).trans ((w i).mean_mono fun p => ?_)
  simpa only [sq_abs] using
    (w i).square_mean_le (fun q => |⟪S.T (r p) v,S.T (r q) v⟫_ℝ|)

end Pythagorean.Spectrum.Unitary

