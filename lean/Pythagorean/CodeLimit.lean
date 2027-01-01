import Pythagorean.CodeDense
import Pythagorean.CodeUnique

/-!
# Reading a phase from a sequence of integer indices

Summable errors in L¹ are enough. Only the decoded phase is
used, so the values of the limit function on divergent sequences
do not affect any identity with the specified law.
-/

noncomputable section

namespace Pythagorean.Codes

open MeasureTheory MeasurableSpace TopologicalSpace Filter Set Function Lines
open scoped Topology ENNReal ComplexConjugate

variable {X : Type} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

abbrev Name := ℕ → ℕ

def rate (n : ℕ) : ℝ := (1/2:ℝ)^n

theorem rate_pos (n : ℕ) : 0 < rate n := by unfold rate; positivity

theorem rate_sum : Summable rate :=
  summable_geometric_of_lt_one (by norm_num) (by norm_num)

variable {μ : Measure X} [IsProbabilityMeasure μ]

theorem fast_limit {f : ℕ → X → ℂ} {g : X → ℂ} (hf : ∀ n, Measurable (f n))
    (hg : Measurable g) (hi : ∀ n, Integrable (fun x => g x - f n x) μ)
    (he : ∀ n, gap μ g (f n) < rate n) :
    ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (g x)) := by
  have hm (n : ℕ) : Measurable (fun x => ‖g x - f n x‖ₑ) := (hg.sub (hf n)).enorm
  have ht : ∫⁻ x, ∑' n, ‖g x - f n x‖ₑ ∂μ ≠ ∞ := by
    rw [lintegral_tsum (fun n => (hm n).aemeasurable)]
    have hs : ∑' n, ENNReal.ofReal (rate n) ≠ ∞ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => (rate_pos n).le) rate_sum]
      exact ENNReal.ofReal_ne_top
    refine ne_top_of_le_ne_top hs (ENNReal.tsum_le_tsum ?_)
    intro n
    rw [← ofReal_integral_norm_eq_lintegral_enorm (hi n)]
    exact ENNReal.ofReal_le_ofReal (he n).le
  filter_upwards [ae_lt_top (Measurable.ennreal_tsum hm) ht] with x hx
  have ha := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
    (ENNReal.tendsto_atTop_zero_of_tsum_ne_top hx.ne)
  apply tendsto_iff_dist_tendsto_zero.mpr
  simpa only [Function.comp_def,dist_comm _ (g x),dist_eq_norm,ENNReal.toReal_zero,toReal_enorm] using ha

def decode (c : Name) (x : X) : Circle :=
  Circle.exp (read (fun n => probes X (c n) x)).arg

theorem decode_meas (X : Type) [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X] :
    Measurable (fun p : Name × X => decode p.1 p.2) := by
  apply Circle.exp.continuous.measurable.comp
  apply Complex.measurable_arg.comp
  apply read_meas.comp
  apply measurable_pi_lambda
  intro n
  have h : Measurable (fun p : Name × X => p.1 n) :=
    (measurable_pi_apply n).comp measurable_fst
  have hm : Measurable (fun p : ℕ × X => probes X p.1 p.2) :=
    measurable_from_prod_countable_right fun i => (probes X i).continuous.measurable
  exact hm.comp (h.prodMk measurable_snd)

theorem decode_ae {h : X → Circle} (hh : Measurable h) {c : Name}
    (hc : ∀ n, gap μ (fun x => (h x:ℂ)) (probes X (c n)) < rate n) :
    decode c =ᵐ[μ] h := by
  have hm := (show Continuous (fun z : Circle => (z:ℂ)) from
    continuous_subtype_val).measurable.comp hh
  have ht := fast_limit (f := fun n => probes X (c n)) (g := fun x => (h x:ℂ))
    (fun _ => (probes X _).continuous.measurable) hm
    (fun n => (phase_integrable hh μ).sub ((probes X (c n)).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))) hc
  filter_upwards [ht] with x hx
  rw [decode,read_limit hx,Circle.exp_arg]

end Pythagorean.Codes

