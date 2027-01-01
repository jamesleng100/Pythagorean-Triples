import Pythagorean.CodeRectangle

/-!
# Jointly measurable representatives of all the generators

Disintegrate the graph of the observed coordinate as a kernel,
so one disintegration works for all parameter values.
-/

noncomputable section

namespace Pythagorean.Codes

open MeasureTheory MeasurableSpace Filter Set Components Cross ContinuousLinearMap
open scoped InnerProductSpace InnerProduct ComplexConjugate

variable {X : Type} [m : MeasurableSpace X] [StandardBorelSpace X]

open ProbabilityTheory
open scoped ProbabilityTheory

variable {Y Z : Type} [MeasurableSpace Y] [MeasurableSpace Z] [StandardBorelSpace Z]
    [Nonempty Z]

theorem slice_mass (K : Kernel Y Z) [IsMarkovKernel K] {π : Z → X} (hp : Measurable π)
    {y : Y} {ν : Measure X} (h : MeasurePreserving π (K y) ν)
    {S : Set X} {R : Set Z} (hs : MeasurableSet S) (hr : MeasurableSet R) :
    (∫ x in S, ((K.map (fun z => (π z,z))).condKernel (y,x)).real R ∂ν) =
      (K y).real (π ⁻¹' S ∩ R) := by
  let g : Z → X × Z := fun z => (π z,z)
  have hg : Measurable g := hp.prodMk measurable_id
  let L := K.map g
  have h₁ : L.fst y = ν := by
    rw [Kernel.fst_apply,show L y = (K y).map g from Kernel.map_apply K hg y,
      Measure.map_map measurable_fst hg]
    exact h.map_eq
  have h₂ : L y (S ×ˢ R) = K y (π ⁻¹' S ∩ R) := Kernel.map_apply' K hg y (hs.prod hr)
  have he : (L.fst ⊗ₖ L.condKernel) y (S ×ˢ R) = K y (π ⁻¹' S ∩ R) := by
    rw [L.disintegrate L.condKernel,h₂]
  rw [Kernel.compProd_apply_prod hs hr,h₁] at he
  have hm : Measurable (fun x => L.condKernel (y,x) R) :=
    (L.condKernel.measurable_coe hr).comp (measurable_const.prodMk measurable_id)
  exact (integral_toReal hm.aemeasurable
    (Eventually.of_forall fun _ => measure_lt_top _ _)).trans (congrArg ENNReal.toReal he)

variable [Nonempty X] (K : Kernel Y (Three X)) [IsMarkovKernel K]

def field (a : Components.Order) (j : ProbeIndex X) (y : Y) (x : X) : ℂ :=
  (((K.map (fun t => (a.i.view t,t))).condKernel (y,x)).real (rect a j) : ℂ)

theorem field_meas (a : Components.Order) (j : ProbeIndex X) :
    Measurable (Function.uncurry (field K a j)) :=
  Complex.continuous_ofReal.measurable.comp
    (((K.map (fun t => (a.i.view t,t))).condKernel.measurable_coe (rect_meas a j)).ennreal_toReal)

theorem field_bound (a : Components.Order) (j : ProbeIndex X) (y : Y) (x : X) :
    ‖field K a j y x‖ ≤ 1 := by
  rw [field,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg measureReal_nonneg]
  exact (measureReal_mono (subset_univ _)).trans_eq probReal_univ

theorem field_at {y : Y} {b : Position → Measure X} [∀ i, IsProbabilityMeasure (b i)]
    (p : Pairs (K y) b) (a : Components.Order) (j : ProbeIndex X) :
    ⇑(generators p a j) =ᵐ[b a.i] field K a j y := by
  have hm : Measurable (field K a j y) :=
    (field_meas K a j).comp (measurable_const.prodMk measurable_id)
  apply generators_read p a j
    (MemLp.of_bound hm.aestronglyMeasurable 1 (Eventually.of_forall (field_bound K a j y)))
  intro S hs
  unfold field
  rw [integral_complex_ofReal]
  exact congrArg Complex.ofReal (slice_mass K (view_meas a.i) (p.marginal a.i) hs (rect_meas a j))

end Pythagorean.Codes

