import Pythagorean.CrossProjection
import Pythagorean.Relative

/-!
# Transporting a complex centring identity across the square
-/

noncomputable section

namespace Pythagorean.Cross

open MeasureTheory Filter Set ContinuousLinearMap Relative
open scoped InnerProductSpace InnerProduct

variable {Ω X Y Z : Type} [m : MeasurableSpace Ω] [n : MeasurableSpace X]
  [k : MeasurableSpace Y] [b : MeasurableSpace Z] {σ : Measure Ω} {μ : Measure X}
  {ν : Measure Y} {ρ : Measure Z} [IsProbabilityMeasure σ] [IsProbabilityMeasure μ]
  [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ] {π : Ω → X} {τ : Ω → Y}
  {j : X → Z} {l : Y → Z}

theorem centred_lift (hp : MeasurePreserving π σ μ) (ht : MeasurePreserving τ σ ν)
    (hj : MeasurePreserving j μ ρ)
    (h : PreservesLaw σ μ π (k.comap τ) (b.comap j))
    {w : Space μ} (hw : ((lift hj)†) w = 0) : ((lift ht)†) (lift hp w) = 0 := by
  have hi := (Lp.memLp w).integrable fact_one_le_two_ennreal.elim
  have hr : Centered μ (b.comap j) (fun x => (w x).re) := by
    rintro _ ⟨S,hs,rfl⟩
    exact (integral_re hi.integrableOn).trans
      (congrArg Complex.re ((adjoint_zero hj w).mp hw S hs))
  have hm : Centered μ (b.comap j) (fun x => (w x).im) := by
    rintro _ ⟨S,hs,rfl⟩
    exact (integral_im hi.integrableOn).trans
      (congrArg Complex.im ((adjoint_zero hj w).mp hw S hs))
  have hg := hp.integrable_comp_of_integrable hi
  refine (adjoint_zero ht _).mpr fun S hs => ?_
  rw [integral_congr_ae (ae_restrict_of_ae (lift_apply hp w))]
  apply Complex.ext
  · exact (integral_re hg.integrableOn).symm.trans (h _ hi.re hr _ ⟨S,hs,rfl⟩)
  exact (integral_im hg.integrableOn).symm.trans (h _ hi.im hm _ ⟨S,hs,rfl⟩)

theorem residual (hp : MeasurePreserving π σ μ) (ht : MeasurePreserving τ σ ν)
    (hj : MeasurePreserving j μ ρ) (hl : MeasurePreserving l ν ρ)
    (he : j ∘ π = l ∘ τ) (h : PreservesLaw σ μ π (k.comap τ) (b.comap j)) (v : Space μ) :
    ((lift ht)†) (lift hp v) = lift hl (((lift hj)†) v) := by
  have hz : ((lift hj)†) (v - lift hj (((lift hj)†) v)) = 0 := by
    rw [map_sub,lift_project,sub_self]
  have hh := centred_lift hp ht hj h hz
  rw [map_sub,← lift_comp hj hp,lift_congr (hj.comp hp) (hl.comp ht) he,lift_comp hl ht,
    map_sub,lift_project] at hh
  exact sub_eq_zero.mp hh

end Pythagorean.Cross

