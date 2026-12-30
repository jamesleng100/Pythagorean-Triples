import Pythagorean.LiftTest
import Pythagorean.JoiningAction

/-!
# From a scalar decomposition on the opposite pair to first independence
-/

noncomputable section

namespace Pythagorean

open MeasureTheory Set Filter Relative TopologicalSpace

variable {V X ι : Type} {W : MeasurableSpace X} [m : MeasurableSpace X] [MeasurableSpace V]
  {μ : Measure X} {ν : Measure V} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {T : Action ν} {S : Action μ} {π : V → X} {J : Joining ν}
  {w : ℕ → Weights} {u : ι → Weights} {P : Ultrafilter ι}

omit [IsProbabilityMeasure μ] in
theorem Joining.first_of_separated (J : Joining ν) (hw : W ≤ m) (hp : Measurable π)
    (hs : Separated J.law (π ∘ left) (tests J.law J.opposite Prod.snd) W)
    {A : Set X} (ha : MeasurableSet[W] A) : J.FirstIndependent (π ⁻¹' A) := by
  intro B hb
  let D : Set (Three V) := Prod.snd ⁻¹' (B ×ˢ B)
  let E := (π ∘ left) ⁻¹' A
  have hd : MeasurableSet D := measurable_snd (hb.prod hb)
  let f := (B ×ˢ B).indicator (fun _ => (1:ℝ))
  have hf : Integrable f J.opposite := (integrable_const _).indicator (hb.prod hb)
  have he : f ∘ Prod.snd = D.indicator (fun _ => (1:ℝ)) := by
    funext t
    change (B ×ˢ B).indicator (fun _ => (1:ℝ)) t.2 = _
    by_cases ht : t.2 ∈ B ×ˢ B
    · rw [indicator_of_mem ht,indicator_of_mem (show t ∈ D from ht)]
    · rw [indicator_of_notMem ht,indicator_of_notMem (show t ∉ D from ht)]
  have ht := hs A ha _ ⟨f,hf,rfl⟩
  have hi : Integrable (D.indicator (fun _ => (1:ℝ))) J.law := (integrable_const _).indicator hd
  rw [he] at ht
  unfold Relative.center at ht
  rw [integral_sub hi.integrableOn (integrable_const _),setIntegral_const,smul_eq_mul,
    setIntegral_indicator hd,integral_indicator hd,setIntegral_const,smul_eq_mul,mul_one,
    setIntegral_const,smul_eq_mul,mul_one] at ht
  have he' : E ∩ D = block (π ⁻¹' A) B := by rfl
  have hd' : D = block univ B := by ext t; simp [D,block,mid,right]
  have hp' : J.law.real E = ν.real (π ⁻¹' A) :=
    congrArg ENNReal.toReal (J.fst.measure_preimage (hp (hw _ ha)).nullMeasurableSet)
  change J.law.real (E ∩ D) - J.law.real E * J.law.real D = 0 at ht
  rw [he',hp',hd'] at ht
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (by finiteness)).mp
  rw [ENNReal.toReal_mul]
  exact sub_eq_zero.mp ht

/-- The opposite-pair test. Each centred function of the pair has the
    same first-coordinate projection, up to arbitrarily small error on
    events, as a bounded function of the pair with mixing self-correlations. -/
def PairDecomposition (w : ℕ → Weights) (π : V → X)
    (J : Joining ν) (R : Action J.opposite) : Prop :=
  ∀ f : V × V → ℝ, Integrable f J.opposite → ∀ ε : ℝ, 0 < ε →
    ∃ g, MixingTest R w g ∧ ∀ A : Set X, MeasurableSet A →
      |(∫ t in (π ∘ left) ⁻¹' A, Relative.center J.law (f ∘ Prod.snd) t ∂J.law) -
        ∫ t in (π ∘ left) ⁻¹' A, g t.2 ∂J.law| < ε

theorem WeightedLimit.first_of_decomposition (h : WeightedLimit T u (P : Filter ι) J)
    (hp : MeasurePreserving π ν μ) (he : ∀ q, ∀ᵐ v ∂ν, π (T.T q v) = S.T q (π v))
    (hd : PairDecomposition w π J h.pairAction)
    {A : Set X} (ha : MeasurableSet[least S w] A) :
    FirstLimit T u P (π ⁻¹' A) := by
  have hW := (least_closed S w).1
  have he' (q t) : Prod.snd (h.action.T q t) = h.pairAction.T q (Prod.snd t) := rfl
  have he₁ (q) : ∀ᵐ t ∂J.law, (π ∘ left) (h.action.T q t) = S.T q ((π ∘ left) t) :=
    J.fst.quasiMeasurePreserving.ae (he q)
  have hc : Decomposition h.action w (π ∘ left) (tests J.law J.opposite Prod.snd) := by
    rintro _ ⟨f,hf,rfl⟩ ε hε
    obtain ⟨g,hg,heq⟩ := hd f hf ε hε
    exact ⟨g ∘ Prod.snd,hg.pull J.pair_proj he',hg.products_in he',heq⟩
  have hs := hc.separated (tests_centered J.pair_proj) (hp.comp J.fst) he₁
  exact h.firstLimit (hp.measurable (hW _ ha)) (J.first_of_separated hW hp.measurable hs ha)

end Pythagorean
