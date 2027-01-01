import Pythagorean.LineCoefficients

/-!
# Real coefficients of a pair of phases
-/

noncomputable section

namespace Pythagorean.Lines

open Filter MeasureTheory Joint Relative Sieve Successive
open scoped Topology ComplexConjugate

scoped instance circleSpace : MeasurableSpace Circle := borel Circle
scoped instance circleBorel : BorelSpace Circle := ⟨rfl⟩

def coord {X : Type} (b : Bool) (F : X → Circle) (x : X) := component b (F x)

def ZeroLine {X : Type} [m : MeasurableSpace X] (μ : Measure X)
    (U : MeasurableSpace X) (F : X → Circle) : Prop :=
  letI : MeasurableSpace X := m
  ∀ b, Centered μ U (coord b F)

theorem parts {X : Type} {U : MeasurableSpace X} {F : X → Circle}
    (hf : Measurable[U,circleSpace] F) (b : Bool) : Bounded U (coord b F) := by
  have hm : Continuous (fun z : Circle => (z : ℂ)) := continuous_subtype_val
  refine ⟨?_,fun x => component_bound b (F x)⟩
  cases b
  · exact (Complex.continuous_re.comp hm).measurable.comp hf
  exact (Complex.continuous_im.comp hm).measurable.comp hf

variable {X : Type} {U : MeasurableSpace X} [m : MeasurableSpace X]
  [StandardBorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {T : Action μ}

theorem scalar_pair (hs : Cube.Structure) (hc : Family.ClosedFactor T secondFamily U)
    {i j : Position} (hij : i ≠ j) {F G : X → Circle} (hf : Measurable F)
    (hg : Measurable G) (hz : ZeroLine μ U F) {w : Param → X → ℂ}
    (hw : ∀ (p : Param) (b : Bool), Bounded U (fun x => component b (w p x))) :
    Tendsto (fun k => (weights k).mean fun p =>
      ∫ x, (w p x * ((F (T.T (i.quot j p) x):ℂ) * conj (G x:ℂ))).re ∂μ) five (𝓝 0) := by
  let a (b d e : Bool) (p : Param) (x : X) :=
    component b (w p x) * (coord d F (T.T (i.quot j p) x) * coord e G x)
  have hi (b d e p) : Integrable (a b d e p) μ := by
    have ht : Bounded m (fun x => coord d F (T.T (i.quot j p) x)) :=
      ⟨(parts hf d).meas.comp (T.preserves _).measurable,fun _ => (parts hf d).bound _⟩
    exact (((hw p b).mono hc.1).mul (ht.mul (parts hg e))).integrable
  have ha (b d e) : Tendsto (fun k => (weights k).mean fun p => ∫ x, a b d e p x ∂μ)
      five (𝓝 0) :=
    varying_coefficient hs hc hij (parts hf d) (parts hg e) (hz d)
      (w := fun p x => component b (w p x)) (fun p => hw p b)
  have ht := (((ha false false false).add (ha false true true)).add
    (ha true false true)).sub (ha true true false)
  rw [zero_add,zero_add,sub_zero] at ht
  refine ht.congr' (Eventually.of_forall fun k => ?_)
  simp only [← Weights.mean_add,← Weights.mean_sub]
  refine (weights k).mean_congr fun p _ => ?_
  rw [← integral_add' (hi false false false p) (hi false true true p),
    ← integral_add' ((hi false false false p).add (hi false true true p)) (hi true false true p),
    ← integral_sub (((hi false false false p).add (hi false true true p)).add
      (hi true false true p)) (hi true true false p)]
  exact integral_congr_ae (Eventually.of_forall fun x => (complex_pair_formula _ _ _).symm)

end Pythagorean.Lines

