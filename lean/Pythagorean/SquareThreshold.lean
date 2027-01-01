import Pythagorean.SquareSlices
import Pythagorean.Energy

/-!
# From L² errors to errors in level sets

A one-sided strip avoids an assumption on the probability of the
level itself. The template threshold sits in the middle of the strip.
-/

noncomputable section

namespace Pythagorean.RelativeSquare

open Filter MeasureTheory Set
open scoped Topology InnerProductSpace symmDiff

variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

def strip (f : X → ℝ) (a δ : ℝ) := f ⁻¹' Ioc a (a + 4*δ)

theorem thin_strip (μ : Measure X) [IsProbabilityMeasure μ] {f : X → ℝ}
    (hf : Measurable f) (a : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ μ.real (strip f a δ) < ε := by
  let s := fun b => f ⁻¹' Ioc a b
  have hh : (⋂ b > a, s b) = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro x hx
    have ha : a < f x := (show f x ∈ Ioc a (a+1) from
      mem_iInter₂.mp hx _ (by linarith : a < a+1)).1
    obtain ⟨b,hb,hx'⟩ := exists_between ha
    exact hx'.not_ge (show f x ∈ Ioc a b from mem_iInter₂.mp hx b hb).2
  have ht := tendsto_measure_biInter_gt (μ := μ) (s := s) (a := a)
    (fun _ _ => (hf measurableSet_Ioc).nullMeasurableSet)
    (fun _ _ _ h _ hx => ⟨hx.1,hx.2.trans h⟩) ⟨a+1,by linarith,measure_ne_top _ _⟩
  rw [hh,measure_empty] at ht
  have hp : 0 < ENNReal.ofReal ε := ENNReal.ofReal_pos.mpr he
  have he' : ∀ᶠ b in 𝓝[>] a, a < b := self_mem_nhdsWithin
  obtain ⟨b,hb,hl⟩ := (he'.and (ht.eventually (gt_mem_nhds hp))).exists
  change a < b at hb
  refine ⟨(b-a)/4,by linarith,?_⟩
  unfold strip Measure.real
  rw [show a + 4*((b-a)/4) = b by ring]
  exact ((ENNReal.toReal_lt_toReal (measure_ne_top μ (s b)) ENNReal.ofReal_ne_top).mpr hl).trans_eq
    (ENNReal.toReal_ofReal he.le)

theorem integral_le_norm (v : Lp ℝ 2 μ) : (∫ x, |v x| ∂μ) ≤ ‖v‖ := by
  have hi := ((Lp.memLp v).integrable fact_one_le_two_ennreal.elim).abs
  have hi' : Integrable (fun x => |v x|^2) μ := by
    simp only [sq_abs]
    simpa only [sq] using integrable_product v v
  have hh := Reference.second_moment (p := fun x => |v x|) (δ := ∫ x, |v x| ∂μ)
    (integral_nonneg fun _ => abs_nonneg _) hi hi' (by rw [probReal_univ,mul_one])
  simp only [probReal_univ,mul_one,sq_abs,← Spectrum.sq_integral] at hh
  exact le_of_sq_le_sq hh (norm_nonneg _)

theorem threshold_error {f g : X → ℝ} (hf : Measurable f)
    {u v : Lp ℝ 2 μ} (hu : ⇑u =ᵐ[μ] f) (a : ℝ) {δ : ℝ} (hd : 0 < δ)
    (hv : ∀ᵐ x ∂μ, |v x - g x| ≤ δ)
    {B : Set X} (hb : MeasurableSet B) (he : ∀ x, x ∈ B ↔ a + 2*δ < g x) :
    μ.real ((f ⁻¹' Ioi a) ∆ B) ≤ μ.real (strip f a δ) + δ⁻¹ * ‖u-v‖ := by
  let E := ((f ⁻¹' Ioi a) ∆ B) \ strip f a δ
  have hm : MeasurableSet E := ((hf measurableSet_Ioi).symmDiff hb).diff (hf measurableSet_Ioc)
  have hh : ∀ᵐ x ∂μ, x ∈ E → δ ≤ |(u-v) x| := by
    filter_upwards [hu,hv,Lp.coeFn_sub u v] with x hx hy hz
    intro he'
    rw [hz,Pi.sub_apply,hx]
    obtain ⟨h₁,h₂⟩ := abs_le.mp hy
    simp only [E,strip,Set.mem_sdiff,mem_symmDiff,mem_preimage,mem_Ioi,mem_Ioc,he] at he'
    rcases he' with ⟨⟨ha,hb'⟩|⟨ha,hb'⟩,hs⟩
    · have ht := not_le.mp fun h => hs ⟨ha,h⟩
      exact le_trans (by linarith) (le_abs_self _)
    exact le_trans (by linarith) (neg_le_abs _)
  have hi := ((Lp.memLp (u-v)).integrable fact_one_le_two_ennreal.elim).abs
  have hl := setIntegral_mono_on_ae (integrable_const δ) hi.integrableOn hm hh
  rw [setIntegral_const,smul_eq_mul] at hl
  have hj : μ.real E ≤ δ⁻¹ * ‖u-v‖ := by
    rw [inv_mul_eq_div,le_div_iff₀ hd]
    exact hl.trans ((setIntegral_le_integral hi (Eventually.of_forall fun _ => abs_nonneg _)).trans
      (integral_le_norm _))
  have hu' : (f ⁻¹' Ioi a) ∆ B ⊆ strip f a δ ∪ E :=
    fun _ hx => or_iff_not_imp_left.mpr fun h => ⟨hx,h⟩
  exact (measureReal_mono hu').trans ((measureReal_union_le _ _).trans (add_le_add le_rfl hj))

end Pythagorean.RelativeSquare

