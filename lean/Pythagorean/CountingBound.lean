import Pythagorean.CountingLaw
import Pythagorean.CountingProduct

/-!
# The transition in the first two slots has a bounded density

Given a first label its partner contributes just one term of
the complete sum over labels at the second point.
-/

noncomputable section

namespace Pythagorean.Codes

open Components Cross MeasureTheory ProbabilityTheory Filter Sating Successive TopologicalSpace
open scoped ENNReal

variable {A : System} {P : Ultrafilter Five}

variable [Nonempty A.X]

namespace Kind

variable (k : Kind A P)


def basePair (y : Three A.X) : Ground A × Ground A := (⟨left y⟩,⟨mid y⟩)

def firstPair (v : Three A.X × Tuple) : Space A × Space A := (project .first v,project .second v)

theorem project_meas (i : Position) : Measurable (project (A := A) i) :=
  ((Ground.wrap_meas.comp (view_meas i)).comp measurable_fst).prodMk
    ((view_meas i).comp measurable_snd)

theorem firstPair_meas : Measurable (firstPair (A := A)) :=
  (project_meas .first).prodMk (project_meas .second)

theorem Regular.over_pair_le {k : Kind A P} {y : Three A.X} (h : k.Regular y)
    (f : Space A × Space A → ℝ≥0∞) :
    k.tuples.fibreSum (f ∘ firstPair) y ≤ k.ground.double k.ground f (basePair y) := by
  let u := (basePair y).1
  let v := (basePair y).2
  let g (c : Name) := k.ground.sumOver f (u,c) v
  have he : k.ground.double k.ground f (basePair y) =
      ∑' t : {t // k.matched y t}, g (Position.first.view t.val) := by
    unfold Enumeration.double
    rw [Enumeration.over_eq (k.ground_full _)]
    exact ((h.corresponds .first).sum g).symm
  rw [he,Enumeration.over_eq h.complete]
  refine ENNReal.tsum_le_tsum fun t => ?_
  have ht := (h.corresponds .second).into t.val t.property
  change f (firstPair (y,t.val)) ≤ k.ground.fibreSum (fun w => f ((u,Position.first.view t.val),w)) v
  rw [Enumeration.over_eq (k.ground_full v)]
  exact ENNReal.le_tsum (f := fun c : {c // k.ground.keep v c} =>
    f ((u,Position.first.view t.val),(v,c.val))) ⟨_,ht⟩

def pairLaw := (k.tuples.lift k.weighted).map firstPair

theorem base_product (A : System) (hs : Cube.Structure) (hp : (P : Filter Five) ≤ five) :
    MeasurePreserving basePair (A.triple P).law ((Ground.law A).prod (Ground.law A)) :=
  (Ground.wrap.prod Ground.wrap).comp (first_two (A.lim P) hp hs A.ergodic)

theorem pair_integral (hs : Cube.Structure) (hp : (P : Filter Five) ≤ five)
    (hc : A.Sated P) {f : Space A × Space A → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ p, f p ∂k.pairLaw) ≤ k.weight⁻¹ * ∫⁻ p, f p ∂k.ζ.prod k.ζ := by
  have hg := k.ground.double_meas k.ground hf
  have hp' := base_product A hs hp
  rw [pairLaw,lintegral_map hf firstPair_meas]
  change (∫⁻ p, (f ∘ firstPair) p ∂k.tuples.lift k.weighted) ≤ _
  rw [k.tuples.lintegral_lift (hf.comp firstPair_meas),ζ,
    k.ground.lintegral_double k.ground hf,← hp'.map_eq,lintegral_map hg hp'.measurable]
  refine le_trans (b := ∫⁻ y, k.ground.double k.ground f (basePair y) ∂k.weighted) ?_ ?_
  · exact lintegral_mono_ae ((k.weighted_compatible hs hp hc).regular.mono fun _ h => h.over_pair_le f)
  rw [weighted,ProbabilityTheory.cond,lintegral_smul_measure,smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (setLIntegral_le_lintegral _ _) bot_le

theorem pair_dominated (hs : Cube.Structure) (hp : (P : Filter Five) ≤ five)
    (hc : A.Sated P) : k.pairLaw ≤ k.weight⁻¹ • (k.ζ.prod k.ζ) := by
  apply Measure.le_iff.mpr
  intro S hS
  have he := k.pair_integral hs hp hc (f := S.indicator 1) (measurable_one.indicator hS)
  rw [lintegral_indicator_one hS,lintegral_indicator_one hS] at he
  exact he

end Kind
end Pythagorean.Codes

