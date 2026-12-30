import Pythagorean.Diagonal
import Pythagorean.Mixing
import Pythagorean.Energy

/-!
# The characteristic-factor test and the pair estimate

The weighted cancellation test has unrestricted sets in the outside slots.
It is stronger than the middle-slot instance of the relative mixing lemma,
where the third set has to belong to the base.
-/

noncomputable section

namespace Pythagorean

open MeasureTheory Set Filter Reference
open scoped ENNReal Topology

variable {V ι : Type*} {Z : MeasurableSpace V} [m : MeasurableSpace V]
  {ν : Measure V} [IsProbabilityMeasure ν] {S : Action ν}
  {u : ι → Weights} {F : Filter ι} {J : Joining ν}

/-- A characteristic-factor hypothesis at the level of weighted averages. -/
def SlotCancellation (S : Action ν) (u : ι → Weights) (F : Filter ι)
    (Z : MeasurableSpace V) : Prop :=
  letI : MeasurableSpace V := m
  ∀ A C : Set V, MeasurableSet A → MeasurableSet C →
    ∀ f : V → ℝ, Integrable f ν → Centered ν Z f →
      (∀ᵐ v ∂ν, |f v| ≤ 1) →
      Tendsto (fun i => (u i).mean fun p =>
        ∫ v in S.sample p ⁻¹' (A ×ˢ (univ ×ˢ C)), f (S.T (posNat p.second) v) ∂ν)
        F (𝓝 0)

theorem WeightedLimit.cancel [F.NeBot] (h : WeightedLimit S u F J)
    (hc : SlotCancellation S u F Z) {A B : Set V} (ha : MeasurableSet A)
    (hb : MeasurableSet B) {f : V → ℝ} (hi : Integrable f ν) (hz : Centered ν Z f)
    (hu : ∀ᵐ v ∂ν, |f v| ≤ 1) :
    (∫ t in A ×ˢ (univ ×ˢ B), f (Pythagorean.mid t) ∂J.law) = 0 :=
  tendsto_nhds_unique (h.mid ha MeasurableSet.univ hb hi) (hc A B ha hb f hi hz hu)


theorem WeightedLimit.projected [F.NeBot] (h : WeightedLimit S u F J)
    (hz : Z ≤ m) (hc : SlotCancellation S u F Z) {r : ℕ} {c : V → Fin r}
    (hm : Measurable c) : Projected J c Z := by
  intro a
  let A := {v | c v = a}
  let E := A ×ˢ ((univ : Set V) ×ˢ A)
  let f := flag c a
  let p := ν[f | Z]
  have ha : MeasurableSet A := measurableSet_eq_fun hm measurable_const
  have he : MeasurableSet E := ha.prod (MeasurableSet.univ.prod ha)
  have hf : Integrable f ν := flag_integrable hm a
  have hp : Integrable p ν := integrable_condExp
  have hcent : Centered ν Z (f - p) := by
    intro L hl
    rw [integral_sub' hf.integrableOn hp.integrableOn]
    exact sub_eq_zero.mpr (setIntegral_condExp hz hf hl).symm
  have hsmall : ∀ᵐ v ∂ν, |(f - p) v| ≤ 1 := by
    filter_upwards [projection_bounds (ν := ν) hz hm a] with v hv
    have hx : f v ∈ Icc (0:ℝ) 1 := flag_bounds c a v
    change p v ∈ Icc (0:ℝ) 1 at hv
    rw [Pi.sub_apply, abs_le]
    constructor <;> linarith [hx.1,hx.2,hv.1,hv.2]
  have heq := h.cancel hc ha ha (hf.sub hp) hcent hsmall
  have hif : Integrable (fun t => f (Pythagorean.mid t)) J.law :=
    J.snd.integrable_comp_of_integrable hf
  have hip : Integrable (fun t => p (Pythagorean.mid t)) J.law :=
    J.snd.integrable_comp_of_integrable hp
  simp only [Pi.sub_apply] at heq
  rw [integral_sub hif.integrableOn hip.integrableOn] at heq
  have hbox : (sameBox c a).indicator (1 : Three V → ℝ) =
      E.indicator (fun t => f (Pythagorean.mid t)) := by
    funext t
    by_cases h₁ : c t.1 = a <;> by_cases h₂ : c t.2.1 = a <;>
      by_cases h₃ : c t.2.2 = a <;>
        simp [sameBox, E, A, f, flag, Pythagorean.mid, h₁, h₂, h₃]
  have hprod : (fun t => f (left t) * (p (Pythagorean.mid t) * f (right t))) =
      E.indicator (fun t => p (Pythagorean.mid t)) := by
    funext t
    by_cases h₁ : c t.1 = a <;> by_cases h₃ : c t.2.2 = a <;>
      simp [E,A,f,flag,left,right,h₁,h₃]
  change J.law.real (sameBox c a) =
    ∫ t, f (left t) * (p (Pythagorean.mid t) * f (right t)) ∂J.law
  have hb : MeasurableSet (sameBox c a) := ha.prod (ha.prod ha)
  rw [← integral_indicator_one hb, hbox, hprod, integral_indicator he,
    integral_indicator he]
  exact sub_eq_zero.mp heq


/-- The real-valued pair limit for equal input sets. -/
def PairLimit (S : Action ν) (u : ι → Weights) (F : Filter ι) (M : MeasurableSpace V) : Prop :=
  letI : MeasurableSpace V := m
  ∀ B : Set V, MeasurableSet B →
    Tendsto (fun i => ((u i).law S).real (block univ B)) F
      (𝓝 (∫ v, ((ν[B.indicator (fun _ => (1:ℝ)) | M]) v)^2 ∂ν))

omit [IsProbabilityMeasure ν] in
theorem WeightedLimit.real_block (h : WeightedLimit S u F J)
    {A B : Set V} (ha : MeasurableSet A) (hb : MeasurableSet B) :
    Tendsto (fun i => ((u i).law S).real (block A B)) F
      (𝓝 (J.law.real (block A B))) :=
  (ENNReal.continuousAt_toReal (measure_ne_top J.law (block A B))).tendsto.comp
    (h A B B ha hb hb)

theorem WeightedLimit.pairBound [F.NeBot] (h : WeightedLimit S u F J)
    (hZ : Z ≤ m) (hp : PairLimit S u F Z) : J.PairBound := by
  intro B hb
  let f := B.indicator (fun _ => (1:ℝ))
  let p := ν[f | Z]
  have hf : Integrable f ν := (integrable_const _).indicator hb
  have hi : Integrable p ν := integrable_condExp
  have h0 : 0 ≤ᵐ[ν] f := Eventually.of_forall fun v => by
    by_cases hv : v ∈ B <;> simp [f, hv]
  have h1 : f ≤ᵐ[ν] (fun _ => (1:ℝ)) := Eventually.of_forall fun v => by
    by_cases hv : v ∈ B <;> simp [f, hv]
  have h2 : p ≤ᵐ[ν] ν[fun _ => (1:ℝ) | Z] := condExp_mono hf (integrable_const _) h1
  rw [condExp_const hZ] at h2
  have hi2 : Integrable (fun v => (p v)^2) ν := by
    simp only [sq]
    refine hi.mul_bdd (c := 1) hi.aestronglyMeasurable ?_
    filter_upwards [condExp_nonneg (m := Z) h0, h2] with v hv hv'
    rw [Real.norm_eq_abs, abs_of_nonneg hv]
    exact hv'
  have hm : ν.real B * ν.real univ ≤ ∫ v, p v ∂ν := by
    unfold p f
    rw [integral_condExp hZ, integral_indicator hb, setIntegral_const, smul_eq_mul,
      probReal_univ, mul_one]
  have hm' := second_moment measureReal_nonneg hi hi2 hm
  have heq := tendsto_nhds_unique (h.real_block MeasurableSet.univ hb) (hp B hb)
  rw [probReal_univ, mul_one] at hm'
  apply (ENNReal.toReal_le_toReal (by finiteness) (measure_ne_top _ _)).mp
  rw [ENNReal.toReal_pow]
  exact hm'.trans_eq heq.symm

end Pythagorean

