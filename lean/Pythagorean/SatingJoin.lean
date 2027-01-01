import Pythagorean.SatingCone
import Pythagorean.SatingProjection

/-!
# Old coordinate tests generate the limiting triple joining
-/

noncomputable section

namespace Pythagorean.Sating.Chain

open Filter MeasureTheory MeasurableSpace Joint Relative Successive

variable (c : Chain)

abbrev tripleLevels (i : ℕ) :=
  (inferInstance : MeasurableSpace (Three (c.A i).X)).comap (tripleMap (c.atStage i))

theorem triple_generation :
    (inferInstance : MeasurableSpace (Three c.Path)) ≤ ⨆ i, c.tripleLevels i := by
  let W := ⨆ i, c.tripleLevels i
  have hp (i : ℕ) : Measurable[W,inferInstance] (tripleMap (c.atStage i)) :=
    Measurable.of_comap_le (le_iSup c.tripleLevels i)
  have h₁ : Measurable[W,MeasurableSpace.pi] (left (V := c.Path)) := by
    let _ : MeasurableSpace (Three c.Path) := W
    exact measurable_pi_lambda _ fun i => measurable_fst.comp (hp i)
  have h₂ : Measurable[W,MeasurableSpace.pi] (mid (V := c.Path)) := by
    let _ : MeasurableSpace (Three c.Path) := W
    exact measurable_pi_lambda _ fun i => (measurable_fst.comp measurable_snd).comp (hp i)
  have h₃ : Measurable[W,MeasurableSpace.pi] (right (V := c.Path)) := by
    let _ : MeasurableSpace (Three c.Path) := W
    exact measurable_pi_lambda _ fun i => (measurable_snd.comp measurable_snd).comp (hp i)
  have hm : Measurable[W,Prod.instMeasurableSpace] (id : Three c.Path → Three c.Path) :=
    h₁.prodMk (h₂.prodMk h₃)
  exact fun _ ha => hm ha

variable {c} {μ : Measure c.Path} [IsProbabilityMeasure μ]
  (h : c.Valid μ) (hs : Cube.Structure) (P : Ultrafilter Five)

theorem Valid.triple_layers : Layers ((h.limit hs).triple P).law c.tripleLevels := by
  refine ⟨fun i => ((h.projection hs i).joining P).measurable.comap_le,?_⟩
  rintro i _ ⟨B,hb,rfl⟩
  refine ⟨_,⟨_,((c.f i).joining P).measurable hb,rfl⟩,?_⟩
  filter_upwards [h.triple_link hs P i] with t ht
  exact congrArg (· ∈ B) ht

theorem Valid.pull_compat (i : ℕ) (g : Lp ℝ 2 ((c.A i).triple P).law) :
    pull ((h.projection hs i).joining P) g =
      pull ((h.projection hs (i+1)).joining P) (pull ((c.f i).joining P) g) :=
  (pull_congr _ (((c.f i).joining P).comp ((h.projection hs (i+1)).joining P))
    (h.triple_link hs P i) g).trans (pull_comp _ _ _)

end Pythagorean.Sating.Chain

