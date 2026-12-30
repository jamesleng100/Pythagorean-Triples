import Pythagorean.Projection
import Pythagorean.Support

/-!
# From a positive projected integral to an actual parameter pair
-/

noncomputable section

namespace Pythagorean

open MeasureTheory Set Filter Reference

variable {V X : Type*} {Z : MeasurableSpace V} [m : MeasurableSpace V]
  [MeasurableSpace X] {ν : Measure V} {μ : Measure X} {J : Joining ν}
  {S : Action ν} {T : Action μ} {r : ℕ}

def sameBox (C : V → Fin r) (a : Fin r) : Set (Three V) :=
  {v | C v = a} ×ˢ ({v | C v = a} ×ˢ {v | C v = a})

/-- This is the diagonal part of the weighted characteristic factor identity. -/
def ProjectedTests (J : Joining ν) (C : V → Fin r) (p : Fin r → V → ℝ) : Prop :=
  ∀ a, J.law.real (sameBox C a) =
    ∫ t, flag C a (left t) * (p a (mid t) * flag C a (right t)) ∂J.law

def Projected (J : Joining ν) (C : V → Fin r) (Z : MeasurableSpace V) : Prop :=
  @ProjectedTests V m ν r J C (fun a => ν[flag C a | Z])

variable {C : V → Fin r}

theorem Projected.positive [IsProbabilityMeasure ν]
    (h : Projected J C Z) (hZ : Z ≤ m) (hc : Measurable C)
    {A B : Set V} (ha : MeasurableSet A) (hb : MeasurableSet B)
    {a : Fin r} (hfirst : ∀ v ∈ A, C v = a)
    (hp : 0 < ∫ t in block A B, (ν[flag C a | Z]) (mid t) * flag C a (right t) ∂J.law) :
    0 < J.law (sameBox C a) := by
  let p := ν[flag C a | Z]
  let F (t : Three V) := p (mid t) * flag C a (right t)
  let H (t : Three V) := flag C a (left t) * F t
  have hi : Integrable F J.law := by
    refine (J.snd.integrable_comp_of_integrable (show Integrable p ν from
      integrable_condExp)).mul_bdd (c := 1)
      (J.thd.integrable_comp_of_integrable (flag_integrable hc a)).aestronglyMeasurable ?_
    filter_upwards with t
    change ‖flag C a (right t)‖ ≤ (1:ℝ)
    rw [Real.norm_eq_abs, abs_of_nonneg (flag_bounds C a _).1]
    exact (flag_bounds C a _).2
  have hi' : Integrable H J.law := by
    refine hi.bdd_mul (c := 1)
      (J.fst.integrable_comp_of_integrable (flag_integrable hc a)).aestronglyMeasurable ?_
    filter_upwards with t
    change ‖flag C a (left t)‖ ≤ (1:ℝ)
    rw [Real.norm_eq_abs, abs_of_nonneg (flag_bounds C a _).1]
    exact (flag_bounds C a _).2
  have hn : 0 ≤ᵐ[J.law] H := by
    have hbnd : ∀ᵐ t ∂J.law, p (mid t) ∈ Icc (0:ℝ) 1 :=
      J.snd.quasiMeasurePreserving.ae (projection_bounds (ν := ν) hZ hc a)
    filter_upwards [hbnd] with t ht
    exact mul_nonneg (flag_bounds _ _ _).1 (mul_nonneg ht.1 (flag_bounds _ _ _).1)
  have he : (∫ t in block A B, F t ∂J.law) = ∫ t in block A B, H t ∂J.law := by
    refine setIntegral_congr_ae (measurable_block ha hb) (Eventually.of_forall ?_)
    intro t ht
    simp only [H, show flag C a (left t) = 1 by simp [flag, hfirst _ ht.1], one_mul]
  have hpos : 0 < J.law.real (sameBox C a) := by
    rw [h a]
    exact (hp.trans_eq he).trans_le (setIntegral_le_integral hi' hn)
  exact (ENNReal.toReal_pos_iff.mp hpos).1

theorem Joining.Supported.hit (h : J.Supported S) (hc : Measurable C)
    {a : Fin r} (hp : 0 < J.law (sameBox C a)) : ∃ p, 0 < ν (S.hit C p) := by
  have hm : MeasurableSet {v | C v = a} := measurableSet_eq_fun hc measurable_const
  obtain ⟨p,hp'⟩ := h _ _ _ hm hm hm hp
  refine ⟨p,hp'.trans_le (measure_mono ?_)⟩
  intro v hv
  exact ⟨hv.1.trans hv.2.1.symm, hv.2.1.trans hv.2.2.symm⟩

/-- A return on an extension descends to the original system. -/
theorem hit_downstairs {π : V → X} (hπ : MeasurePreserving π ν μ)
    (he : ∀ q, ∀ᵐ v ∂ν, π (S.T q v) = T.T q (π v))
    {C₀ : X → Fin r} (hC : Measurable C₀)
    {p : Param} (hp : 0 < ν (S.hit (C₀ ∘ π) p)) : 0 < μ (T.hit C₀ p) := by
  rw [← hπ.measure_preimage (T.measurable_hit C₀ hC p).nullMeasurableSet]
  refine hp.trans_le (measure_mono_ae ?_)
  filter_upwards [he (posNat p.first), he (posNat p.second), he (posNat p.third)]
    with v ha hb hc hv
  change Same (S.orbit (C₀ ∘ π) v) p.first p.second p.third at hv
  change Same (T.orbit C₀ (π v)) p.first p.second p.third
  simpa only [Same, Action.orbit, Function.comp_apply, ha, hb, hc] using hv

end Pythagorean

