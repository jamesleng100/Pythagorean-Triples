import Pythagorean.ComponentCosts

/-!
# Relative closure descends through an invariant disintegration

The proof uses the countable family of kernel differences. Each test
may choose its own finer filter. Approximability is required on the
whole original filter and therefore on every such refinement.
-/

noncomputable section

namespace Pythagorean.Components

open MeasureTheory ProbabilityTheory Filter Set Relative Joint Successive Sieve
open scoped Topology ProbabilityTheory

variable {X : Type} {U V : MeasurableSpace X} [m : MeasurableSpace X]
  {μ : Measure X} [IsProbabilityMeasure μ] {T : Action μ}

theorem approx_zero {K : Kernel X X} [IsMarkovKernel K] (hs : K ∘ₘ μ = μ)
    {A : Set X} (ha : Family.Approximable T secondFamily (fixed μ K) A)
    {f : X → ℝ} (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1)
    {P : Ultrafilter Five} (hp : (P : Filter Five) ≤ five)
    (ht : Tendsto (fun i => doubleMean (weights i) (fun p q => ∫ y, cap K T.T f p q y ∂μ))
      (P : Filter Five) (𝓝 0)) : (∫ x in A, f x ∂μ) = 0 := by
  let w : Family Five := { u := weights, lim := P, r := legTwo }
  have ha' : Family.Approximable T w (fixed μ K) A := by
    refine ⟨ha.1,fun ε he => ?_⟩
    obtain ⟨I,hI,h⟩ := ha.2 ε he
    exact ⟨I,hI,h.filter_mono hp⟩
  have h := cap_majorizes (T := T) hf hb hs w rfl
  exact ha'.majorized fixed_le (MeasurePreserving.id μ)
    (fun _ => Eventually.of_forall fun _ => rfl) (bounded_int hf hb)
    ⟨1,one_pos,Eventually.of_forall hb⟩ ht h

variable [StandardBorelSpace X]

theorem closed_components (hs : Cube.Structure) (hc : Family.ClosedFactor T secondFamily U)
    (hv : V ≤ m) (hle : V ≤ U) :
    ∀ᵐ x ∂μ, ∀ S : Action (conditional μ hv x), S.T = T.T →
      Family.ClosedFactor S secondFamily (fixed (conditional μ hv x) (conditional μ hc.1)) := by
  let K := conditional μ hc.1
  letI : Countable (samples X) := (samples_countable X).to_subtype
  have hd (A : samples X) := component_cost (difference_meas K (sample_meas A.2))
    (difference_bound K A.1) hs hc (difference_centered hc.1 (sample_meas A.2)) hv
  have he (q) := passes hv (equivariant hc.1 hc.2.1 q)
  filter_upwards [tower (μ := μ) hv hc.1 hle,ae_all_iff.mpr he,ae_all_iff.mpr hd]
    with x hx he' hd' S hS
  refine ⟨fixed_le,fixed_invariant (fun q => ?_),?_⟩
  · rw [hS]
    exact he' q
  intro A ha
  apply fixed_of_tests hx ha.1
  intro B hb
  obtain ⟨P,hp,ht⟩ := hd' ⟨B,hb⟩
  refine approx_zero hx ha (difference_meas K (sample_meas hb)) (difference_bound K B) hp ?_
  rw [hS]
  exact ht

end Pythagorean.Components

