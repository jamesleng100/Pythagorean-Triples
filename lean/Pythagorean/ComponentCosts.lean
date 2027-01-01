import Pythagorean.ComponentCapacity
import Pythagorean.SquareStability

/-!
# Passing relative cancellation to a component

For a single bounded centred test the component cost has zero as
a cluster value. The conditional law remains the global kernel.
-/

noncomputable section

namespace Pythagorean.Components

open MeasureTheory ProbabilityTheory Filter Set Relative RelativeSquare Joint Successive Sieve
open scoped Topology ProbabilityTheory

variable {X : Type} {U V : MeasurableSpace X} [m : MeasurableSpace X]
  [StandardBorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {T : Action μ}
  {f : X → ℝ} (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1)

include hf hb

theorem cap_le (T : Action μ) (hu : U ≤ m) (b : Test μ) (he : ⇑b.v =ᵐ[μ] f) (p q : Param) :
    (∫ x, cap (conditional μ hu) T.T f p q x ∂μ) ≤ cost T secondFamily hu b p q := by
  let v := b.act T (legTwo p)
  let z := b.act T (legTwo q)
  have hd : ⇑(z.times v.v) =ᵐ[μ] edge T.T f p q := by
    filter_upwards [z.times_apply v.v,b.act_apply T (legTwo p),b.act_apply T (legTwo q),
      (T.preserves (legTwo p)).quasiMeasurePreserving.ae he,
      (T.preserves (legTwo q)).quasiMeasurePreserving.ae he] with x hx hp hq hp' hq'
    simp only [hx,v,z,hp,hq,Function.comp_apply,hp',hq',edge]
  have hm (r) := (T.preserves r).measurable
  have hi : Integrable (edge T.T f p q) μ :=
    bounded_int (edge_meas hm hf p q) (edge_bound hb T.T p q)
  have hh := ((project_apply hu (z.times v.v)).trans (condExp_congr_ae hd)).trans
    (local_mean hu hi).symm
  refine le_trans (le_of_eq ?_) (integral_le_norm (project hu (z.times v.v)))
  exact integral_congr_ae (hh.symm.mono fun _ h => congrArg abs h)

theorem total_zero (hs : Cube.Structure) (hc : Family.ClosedFactor T secondFamily U)
    (hz : Centered μ U f) :
    Tendsto (fun i => ∫ x, total (conditional μ hc.1) T.T f (weights i) x ∂μ)
      five (𝓝 0) := by
  obtain ⟨b,he⟩ := bounded_rep (bounded_int (μ := μ) hf hb) ⟨1,Eventually.of_forall hb⟩
  have hz' : Centered μ U (⇑b.v) := fun A ha =>
    (integral_congr_ae (ae_restrict_of_ae he)).trans (hz A ha)
  have ht := cost_zero T secondFamily hc.1 b hc (second_scalar hs.scalar_cancellation) hz'
  have hm (q) := (T.preserves q).measurable
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht ?_ ?_
  · exact fun i => integral_nonneg fun _ => (weights i).mean_nonneg fun _ =>
      (weights i).mean_nonneg fun _ => abs_nonneg _
  intro i
  dsimp only
  rw [total_integral hm hf hb]
  exact (weights i).mean_mono fun p => (weights i).mean_mono fun q =>
    cap_le hf hb T hc.1 b he p q

theorem component_cost (hs : Cube.Structure) (hc : Family.ClosedFactor T secondFamily U)
    (hz : Centered μ U f) (hv : V ≤ m) :
    ∀ᵐ x ∂μ, ∃ P : Ultrafilter Five, (P : Filter Five) ≤ five ∧
      Tendsto (fun i => doubleMean (weights i)
        (fun p q => ∫ y, cap (conditional μ hc.1) T.T f p q y ∂conditional μ hv x))
        (P : Filter Five) (𝓝 0) := by
  have hm (q) := (T.preserves q).measurable
  have hh (i) : Measurable (total (conditional μ hc.1) T.T f (weights i)) :=
    mean_measurable _ fun p => mean_measurable _ fun q => cap_meas hm hf _ p q
  have h₀ (i x) : 0 ≤ total (conditional μ hc.1) T.T f (weights i) x :=
    (weights i).mean_nonneg fun _ => (weights i).mean_nonneg fun _ => abs_nonneg _
  have ht := localize hv fatou_five hh h₀ (fun i => total_bound hm hf hb _ (weights i))
    (total_zero hf hb hs hc hz)
  filter_upwards [ht] with x hx
  obtain ⟨P,hp,h⟩ := hx
  exact ⟨P,hp,h.congr' (Eventually.of_forall fun i => total_integral hm hf hb _ _)⟩

end Pythagorean.Components

