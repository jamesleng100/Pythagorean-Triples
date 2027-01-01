import Pythagorean.FHStrong

/-!
# The form for a probability law on the space of multiplicative functions
-/

noncomputable section

namespace Pythagorean.Cube.FH

open Filter Finset Sieve Concentration
open scoped Topology ComplexConjugate

open MeasureTheory

/-- Positive-integer functions are encoded by setting the unused coordinate
at zero to zero. The space carries its coordinate measurable structure. -/
def functions : Set (ℕ → ℂ) := {f | Multiplicative f ∧ f 0 = 0}

def canonical : Ensemble functions where
  value f := f.val
  law f := f.property.1
  coord n _ := (measurable_pi_apply n).comp measurable_subtype_coe

/-- A probability law on the functions themselves. The arbitrary positive
function G prescribes the uniformity target 1/G(Q,R,ε). See Theorem 2.1
and the parameter choice in §8.10 of Frantzikinakis and Host. -/
theorem structure_law {d : ℕ} (ho : AtOrder d) {ε : ℝ} (he : 0 < ε)
    (G : ℕ → ℕ → ℝ → ℝ) (hg : ∀ Q R, 0 < Q → 0 < R → 0 < G Q R ε) :
    ∃ B : ℕ, 0 < B ∧ ∀ M N : ℕ, ∀ [Fact M.Prime], 2*B ≤ M → N ≤ M →
      ∀ (ν : Measure functions) [IsProbabilityMeasure ν],
        ∃ Q R : ℕ, 0 < Q ∧ Q ≤ B ∧ 0 < R ∧ R ≤ B ∧
        ∃ K L : ZMod M → ℂ, PositiveKernel K ∧ PositiveKernel L ∧
          (∀ f, Multiplicative f → Three d Q R N (fun q r => 1/G q r ε) K L f) ∧
          avg (fun x => ∫ f : functions, ‖Error N K L f.val x‖ ∂ν) ≤ ε := by
  obtain ⟨B,hb,ht⟩ := structure_II.{0} ho he (δ := fun q r => 1/G q r ε)
    (fun q r hq hr => one_div_pos.mpr (hg q r hq hr))
  exact ⟨B,hb,fun M N _ hm hn ν _ => ht M N hm hn ν canonical⟩

end Pythagorean.Cube.FH

