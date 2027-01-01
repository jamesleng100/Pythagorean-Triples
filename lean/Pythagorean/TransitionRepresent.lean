import Pythagorean.TransitionRead
import Pythagorean.TransitionKernel
import Pythagorean.TransitionRowVector

/-!
# A measurable family of representing vectors and its motion along matches
-/

noncomputable section

namespace Pythagorean.Cross

open MeasureTheory Filter Set
open scoped ENNReal InnerProductSpace InnerProduct ComplexConjugate

variable {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X]
  {σ : Measure Ω} {μ : Measure X} [SigmaFinite μ] {a b : Ω → X} {C : ℝ≥0∞}


open ContinuousLinearMap TopologicalSpace

structure Represents (μ : Measure X) (M : Space μ →L[ℂ] Space μ) (ψ : X → Space μ) : Prop where
  meas : StronglyMeasurable ψ
  nz : ∀ᵐ x ∂μ, ψ x ≠ 0
  eval : ∀ f : Space μ, ∀ᵐ x ∂μ, ⟪ψ x,f⟫_ℂ = M f x

variable [SecondCountableTopology (Space μ)]

theorem Density.exists_representation (d : Density σ μ a b C) :
    ∃ ψ, Represents μ (markov d.left d.right) ψ := by
  let M := markov d.left d.right
  let v := denseSeq (Space μ)
  obtain ⟨F,hF,he⟩ := read_vectors (Space μ)
  let r (x : X) := fun n => M (v n) x
  have hr : Measurable r := measurable_pi_lambda _ fun n => (Lp.stronglyMeasurable _).measurable
  let ψ := F ∘ r
  have hv : ∀ᵐ x ∂μ, ψ x ≠ 0 ∧ ∀ f : Space μ,
      ⟪ψ x,f⟫_ℂ = ∫ y, (Density.derivative σ μ a b (x,y)).toReal • f y ∂μ := by
    filter_upwards [d.vector_rows,ae_all_iff.mpr fun n => d.average (v n)] with x hx ht
    obtain ⟨w,hw,hh⟩ := hx
    have hs : r x = fun n => ⟪w,denseSeq (Space μ) n⟫_ℂ :=
      funext fun n => (ht n).trans (hh (v n)).symm
    have hm : ψ x = w := (congrArg F hs).trans (he w)
    rw [hm]
    exact ⟨hw,hh⟩
  refine ⟨ψ,hF.comp_measurable hr,hv.mono (fun _ h => h.1),?_⟩
  intro f
  filter_upwards [hv,d.average f] with x hx ht
  exact (hx.2 f).trans ht.symm

namespace Represents

variable {M : Space μ →L[ℂ] Space μ} {ψ : X → Space μ} (r : Represents μ M ψ)

include r

theorem motion (ha : MeasurePreserving a σ μ) (hb : MeasurePreserving b σ μ)
    (K : Space μ →L[ℂ] Space μ)
    (h : ∀ f : Space μ, ∀ᵐ w ∂σ, M f (b w) = M (K f) (a w)) :
    ∀ᵐ w ∂σ, ψ (b w) = (K†) (ψ (a w)) := by
  have he (f : Space μ) : ∀ᵐ w ∂σ, ⟪ψ (b w),f⟫_ℂ = ⟪(K†) (ψ (a w)),f⟫_ℂ := by
    filter_upwards [h f,hb.quasiMeasurePreserving.ae (r.eval f),
      ha.quasiMeasurePreserving.ae (r.eval (K f))] with w hw h₁ h₂
    rw [adjoint_inner_left,h₁,h₂,hw]
  filter_upwards [ae_all_iff.mpr fun n => he (denseSeq (Space μ) n)] with w hw
  exact eq_of_dense_inner hw

omit r in
theorem pair_distance {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {F G : H →L[ℂ] H} (hf : ∀ x, ‖F x‖ ≤ ‖x‖) (hg : ∀ x, ‖G x‖ ≤ ‖x‖)
    {x y z t : H} (h₁ : F x = z) (h₂ : F y = t) (h₃ : G z = x) (h₄ : G t = y) :
    dist x y = dist z t := by
  rw [dist_eq_norm,dist_eq_norm]
  have h := hg (z-t)
  have h' := hf (x-y)
  rw [map_sub,h₃,h₄] at h
  rw [map_sub,h₁,h₂] at h'
  exact le_antisymm h h'

end Represents
end Pythagorean.Cross

