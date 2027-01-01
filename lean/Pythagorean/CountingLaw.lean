import Pythagorean.CountingMatches

/-!
# Conditioning the weighted joining on the component event of a type
-/

noncomputable section

namespace Pythagorean.Codes

open Components Cross MeasureTheory ProbabilityTheory Filter Sating Successive TopologicalSpace
open scoped ENNReal

variable {A : System} {P : Ultrafilter Five}

variable [Nonempty A.X]

namespace Kind

variable (k : Kind A P)


open scoped ProbabilityTheory

def event : Set (Three A.X) := {d | k.F.active k.τ d}
def weight : ℝ≥0∞ := (A.triple P).law k.event
def weighted := ProbabilityTheory.cond (A.triple P).law k.event

theorem event_meas : MeasurableSet k.event := k.F.active_meas k.τ

theorem weight_pos (hs : Cube.Structure) (hp : (P : Filter Five) ≤ five) (hc : A.Sated P) :
    0 < k.weight := k.F.active_positive hs hp hc k.realized

theorem weighted_prob (hs : Cube.Structure) (hp : (P : Filter Five) ≤ five) (hc : A.Sated P) :
    IsProbabilityMeasure k.weighted := cond_isProbabilityMeasure (k.weight_pos hs hp hc).ne'

theorem weighted_ac : k.weighted ≪ (A.triple P).law := cond_absolutelyContinuous

theorem in_event : ∀ᵐ d ∂k.weighted, k.F.active k.τ d := ae_cond_mem k.event_meas

theorem weighted_stationary : column A P ∘ₘ k.weighted = k.weighted := by
  have hi := invariants_le (Components.action A P)
  have he : MeasurableSet[fixed (A.triple P).law (column A P)] k.event :=
    le_fixed (A.triple P).law hi _ (k.F.active_invariant k.τ)
  rw [weighted,ProbabilityTheory.cond,Measure.comp_smul,
    stable_restriction (stationary hi) he]

theorem weighted_marginal (hs : Cube.Structure) (hp : (P : Filter Five) ≤ five)
    (hc : A.Sated P) (i : Position) : MeasurePreserving i.view k.weighted A.μ := by
  letI := k.weighted_prob hs hp hc
  have hm := view_meas (X := A.X) i
  refine ⟨hm,Measure.ext fun S hS => ?_⟩
  rw [Measure.map_apply hm hS]
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  have he : k.weighted.real (i.view ⁻¹' S) = ∫ d, (column A P d).real (i.view ⁻¹' S) ∂k.weighted := by
    have h := real_mixture (μ := k.weighted) (column A P) (hm hS)
    rwa [k.weighted_stationary] at h
  refine he.trans ?_
  have hh : (fun d => (column A P d).real (i.view ⁻¹' S)) =ᵐ[k.weighted] fun _ => A.μ.real S := by
    filter_upwards [k.weighted_ac.ae_le (good_components A hs hp)] with d hd
    exact congrArg ENNReal.toReal ((hd.marginal i).measure_preimage hS.nullMeasurableSet)
  rw [integral_congr_ae hh,integral_const,probReal_univ,one_smul]
  rfl

theorem weighted_compatible (hs : Cube.Structure) (hp : (P : Filter Five) ≤ five)
    (hc : A.Sated P) : k.CompatibleLaw k.weighted := by
  refine ⟨k.weighted_marginal hs hp hc,?_⟩
  filter_upwards [k.weighted_ac.ae_le (k.epoch hs hp hc),k.in_event] with y hy he
  exact hy he

theorem weighted_pair_bound (hs : Cube.Structure) (hp : (P : Filter Five) ≤ five)
    {S : Set (A.X × A.X)} (hS : MeasurableSet S) :
    k.weighted ((fun y => (left y,mid y)) ⁻¹' S) ≤ k.weight⁻¹ * (A.μ.prod A.μ) S := by
  rw [weighted,cond_apply k.event_meas]
  refine mul_le_mul_of_nonneg_left ?_ bot_le
  exact (measure_mono Set.inter_subset_right).trans_eq
    ((first_two (A.lim P) hp hs A.ergodic).measure_preimage hS.nullMeasurableSet)

end Kind
end Pythagorean.Codes

