import Pythagorean.Energy
import Pythagorean.Error
import Pythagorean.Projection

/-!
# Projected mass on a reference rectangle
-/

noncomputable section

namespace Pythagorean.Reference

open MeasureTheory Filter Set

variable {V : Type*} {W Z : MeasurableSpace V} [m : MeasurableSpace V] {ν : Measure V} [IsProbabilityMeasure ν]
  {J : Joining ν} {r : ℕ}
  {C : V → Fin r} {d : Fin r → V → ℝ} {δ ε : ℝ}

/-- Compute the first and second moments that are retained on a reference
    rectangle. Both are tested in the third position. -/
theorem block_moments (hW : W ≤ Z) (hZ : Z ≤ m) (hs : J.Stable W)
    (hd : Means ν W C d) (hc : Measurable C)
    {A B : Set V} (ha : MeasurableSet A) (hb : MeasurableSet[W] B)
    (a : Fin r) (hl : ∀ v ∈ B, δ ≤ d a v) :
    let p := ν[flag C a | Z]
    δ * J.law.real (block A B) ≤ (∫ t in block A B, p (right t) ∂J.law) ∧
    (∫ t in block A B, p (right t) * flag C a (right t) ∂J.law) =
      ∫ t in block A B, (p (right t))^2 ∂J.law := by
  let p := ν[flag C a | Z]
  have hp : Integrable p ν := integrable_condExp
  have hm := measurable_block ha (hZ _ (hW _ hb))
  have h1 := (hs _ _ ha hb p (d a) hp (hd.integrable a) (fun L hL =>
    (setIntegral_condExp hZ (flag_integrable hc a) (hW _ hL)).trans (hd.integral a L hL))).2
  refine ⟨?_, (hs _ _ ha hb _ _ (flag_product hp hc a) (projection_square hZ hc a)
    (fun L hL => projection_identity hZ hc a (hW _ hL))).2⟩
  have h2 := setIntegral_mono_on (integrable_const δ)
    (J.thd.integrable_comp_of_integrable (hd.integrable a)).integrableOn hm
    (fun t ht => hl _ ht.2.2)
  rw [setIntegral_const, smul_eq_mul, mul_comm] at h2
  exact h2.trans_eq h1.symm


omit [IsProbabilityMeasure ν] in
theorem component_error {R p u : V → ℝ} (hr : Integrable R ν)
    (herr : ∀ v, |p v - u v| ≤ R v) (hint : Integrable (fun v => |p v-u v|) ν)
    {i : Three V → V} (hi : MeasurePreserving i J.law ν) {E : Set (Three V)}
    (h : (∫ t in E, R (i t) ∂J.law) ≤ ε * J.law.real E) :
    (∫ t in E, |p (i t) - u (i t)| ∂J.law) ≤ ε * J.law.real E :=
  (integral_mono (hi.integrable_comp_of_integrable hint).integrableOn
    (hi.integrable_comp_of_integrable hr).integrableOn (fun _ => herr _)).trans h

/-- Quantitative error loss is three times the target approximation scale. -/
theorem block_energy (hW : W ≤ Z) (hZ : Z ≤ m) (hs : J.Stable W)
    (hd : Means ν W C d) (hc : Measurable C)
    {A B : Set V} (ha : MeasurableSet A) (hb : MeasurableSet[W] B)
    (a : Fin r) (hδ : 0 ≤ δ) (hl : ∀ v ∈ B, δ ≤ d a v)
    {R u : V → ℝ} (hr : Integrable R ν)
    (he : ∀ v ∈ B, (ν[R | W]) v ≤ ε)
    (herr : ∀ v, |(ν[flag C a | Z]) v - u v| ≤ R v)
    (hint : Integrable (fun v => |(ν[flag C a | Z]) v - u v|) ν)
    (hclose : ∀ᵐ t ∂J.law, t ∈ block A B → |u (mid t) - u (right t)| ≤ ε) :
    (δ^2 - 3*ε) * J.law.real (block A B) ≤
      ∫ t in block A B, (ν[flag C a | Z]) (mid t) * flag C a (right t) ∂J.law := by
  let p := ν[flag C a | Z]
  let E := block A B
  have hm := measurable_block ha (hZ _ (hW _ hb))
  have hp : Integrable p ν := integrable_condExp
  obtain ⟨hmean,hproj⟩ := block_moments hW hZ hs hd hc ha hb a hl
  obtain ⟨he₂,he₃⟩ := block_errors (hW.trans hZ) hs ha hb hr he
  have h₂ := component_error hr herr hint J.snd he₂
  have h₃ := component_error hr herr hint J.thd he₃
  have hpf : Integrable (fun t => p (mid t) * flag C a (right t)) J.law := by
    refine (J.snd.integrable_comp_of_integrable hp).mul_bdd (c := 1)
      (J.thd.integrable_comp_of_integrable (flag_integrable hc a)).aestronglyMeasurable ?_
    filter_upwards with t
    change ‖flag C a (right t)‖ ≤ (1:ℝ)
    rw [Real.norm_eq_abs, abs_of_nonneg (flag_bounds C a _).1]
    exact (flag_bounds C a _).2
  have hmass : (J.law.restrict E).real univ = J.law.real E :=
    measureReal_restrict_apply_univ _
  rw [← hmass] at hmean h₂ h₃ ⊢
  exact projected_bound (μ := J.law.restrict E) (p := p ∘ mid) (q := p ∘ right)
    (u := u ∘ mid) (v := u ∘ right) (f := flag C a ∘ right) hδ
    (J.thd.integrable_comp_of_integrable hp).integrableOn
    (J.thd.integrable_comp_of_integrable (projection_square hZ hc a)).integrableOn
    (J.thd.integrable_comp_of_integrable (flag_product hp hc a)).integrableOn
    hpf.integrableOn (J.snd.integrable_comp_of_integrable hint).integrableOn
    (J.thd.integrable_comp_of_integrable hint).integrableOn
    (Eventually.of_forall fun _ => flag_bounds C a _) hmean hproj h₂ h₃
    ((ae_restrict_iff' hm).mpr hclose)

end Pythagorean.Reference
