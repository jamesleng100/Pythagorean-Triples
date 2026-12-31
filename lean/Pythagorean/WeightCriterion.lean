import Pythagorean.LocalLimit
import Pythagorean.SpectralCriterion

/-!
# The partition implication for the explicit prime-block weights
-/

noncomputable section

namespace Pythagorean

open Filter Labels Sieve Successive

theorem partitionRegular_of_box_weights {P : Ultrafilter Five} {w : ℕ → Weights}
    (hp : (P : Filter Five) ≤ five) (hs : Sieve.Cancellation)
    (h₁ : PrimeFieldProblem weights P) (h₂ : RationalFieldProblem weights P)
    (hr : RepresentationProblem w weights P) : PartitionRegular :=
  partitionRegular_of_dichotomy fatou_five hp transfer (dichotomy_of_cancellation hs) h₁ h₂ hr

theorem partitionRegular_of_box_estimates (hs : Sieve.Cancellation)
    (h : ∀ P : Ultrafilter Five, (P : Filter Five) ≤ five →
      PrimeFieldProblem weights P ∧ RationalFieldProblem weights P ∧
      ∃ w : ℕ → Weights, RepresentationProblem w weights P) : PartitionRegular := by
  have : five.NeBot := by
    constructor
    intro he
    have ht : ∀ᶠ _ in five, False := by rw [he]; simp
    obtain ⟨_,h₁⟩ := (eventually_curry_iff.mp ht).exists
    obtain ⟨_,h₂⟩ := (eventually_curry_iff.mp h₁).exists
    obtain ⟨_,h₃⟩ := (eventually_curry_iff.mp h₂).exists
    obtain ⟨_,h₄⟩ := (eventually_curry_iff.mp h₃).exists
    exact h₄.exists.choose_spec
  let P := Ultrafilter.of five
  have hp : (P : Filter Five) ≤ five := Ultrafilter.of_le _
  obtain ⟨h₁,h₂,w,hr⟩ := h P hp
  exact partitionRegular_of_box_weights hp hs h₁ h₂ hr

end Pythagorean
