import Mathlib

/-!
# A common probability measure from approximations on every finite list
-/

noncomputable section

namespace Pythagorean.Spectrum

open Set TopologicalSpace MeasureTheory
open scoped BoundedContinuousFunction

variable {X I : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [CompactSpace X] [MetrizableSpace X]

theorem exact_moments (f : I → X → ℝ) (hf : ∀ i, Continuous (f i)) (c : I → ℝ)
    (h : ∀ s : Finset I, ∀ ε : ℝ, 0 < ε → ∃ μ : ProbabilityMeasure X,
      ∀ i ∈ s, |(∫ x, f i x ∂μ) - c i| ≤ ε) :
    ∃ μ : ProbabilityMeasure X, ∀ i, (∫ x, f i x ∂μ) = c i := by
  classical
  let J := I × {a : ℝ // 0 < a}
  let K := fun j : J => {μ : ProbabilityMeasure X | |(∫ x, f j.1 x ∂μ) - c j.1| ≤ j.2.val}
  have hk (j) : IsClosed (K j) := by
    let g : X →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact ⟨f j.1,hf _⟩
    have hg : Continuous (fun μ : ProbabilityMeasure X => ∫ x, f j.1 x ∂μ) :=
      ProbabilityMeasure.continuous_integral_boundedContinuousFunction g
    exact isClosed_le (hg.sub continuous_const).abs continuous_const
  have h₀ : (⋂ j, K j).Nonempty := by
    apply CompactSpace.iInter_nonempty hk
    intro s
    by_cases hs : s.Nonempty
    · obtain ⟨j,hj,hm⟩ := Finset.exists_min_image s (fun y => y.2.val) hs
      obtain ⟨μ,hμ⟩ := h (s.image Prod.fst) _ j.2.property
      exact ⟨μ,mem_iInter₂.mpr fun i hi =>
        (hμ i.1 (Finset.mem_image_of_mem Prod.fst hi)).trans (hm i hi)⟩
    · obtain ⟨μ,_⟩ := h ∅ 1 one_pos
      exact ⟨μ,mem_iInter₂.mpr fun _ hi => (hs ⟨_,hi⟩).elim⟩
  obtain ⟨μ,hμ⟩ := h₀
  refine ⟨μ,?_⟩
  intro i
  by_contra hn
  have hh := abs_pos.mpr (sub_ne_zero.mpr hn)
  exact (half_lt_self hh).not_ge (mem_iInter.mp hμ (i,⟨_,half_pos hh⟩))

end Pythagorean.Spectrum
