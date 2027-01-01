import Pythagorean.FHIteration
import Pythagorean.FHStructure

/-!
# Frantzikinakis–Host structure theorem II with an averaged error
-/

noncomputable section

namespace Pythagorean.Cube.FH

open Filter Finset Sieve Concentration
open scoped Topology ComplexConjugate

open MeasureTheory

variable {M : ℕ} [Fact M.Prime]

def Noise (N : ℕ) (K : ZMod M → ℂ) (f : ℕ → ℂ) := cut N M f - smooth N K f

def Error (N : ℕ) (K L : ZMod M → ℂ) (f : ℕ → ℂ) := smooth N L f - smooth N K f

theorem split_three (N : ℕ) (K L : ZMod M → ℂ) (f : ℕ → ℂ) :
    cut N M f = smooth N K f + Noise N L f + Error N K L f ∧
    smooth N K f + Error N K L f = smooth N L f := by
  unfold Noise Error
  constructor <;> abel

def PositiveKernel (K : ZMod M → ℂ) := (∀ x, K x = (‖K x‖:ℂ)) ∧ cmean K = 1

/-- The error between two smoothings is small on average. The structured
part itself fixes the required uniformity, through an arbitrary positive
function δ of its two integer parameters. -/
def Three (d Q R N : ℕ) (δ : ℕ → ℕ → ℝ) (K L : ZMod M → ℂ) (f : ℕ → ℂ) :=
  (cut N M f = smooth N K f + Noise N L f + Error N K L f ∧
   smooth N K f + Error N K L f = smooth N L f) ∧
  Plan.Structured Q R (smooth N K f) ∧
  (∀ x, ‖smooth N L f x‖ ≤ 1) ∧
  (∀ x, ‖Noise N L f x‖ ≤ 2) ∧ (∀ x, ‖Error N K L f x‖ ≤ 2) ∧
  moment d (Noise N L f) ≤ (δ Q R)^(2^(d+1))

universe u

/-- The selected period, complexity and the two kernels can depend on the
cycle, the prefix length and the distribution. Their bounds are uniform
in all those choices. Each pair of kernels works for every individual f. -/
theorem structure_II {d : ℕ} (ho : AtOrder d) {ε : ℝ} (he : 0 < ε)
    {δ : ℕ → ℕ → ℝ} (hδ : ∀ Q R, 0 < Q → 0 < R → 0 < δ Q R) :
    ∃ B : ℕ, 0 < B ∧ ∀ M N : ℕ, ∀ [Fact M.Prime], 2*B ≤ M → N ≤ M →
      ∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (F : Ensemble Ω),
        ∃ Q R : ℕ, 0 < Q ∧ Q ≤ B ∧ 0 < R ∧ R ≤ B ∧
        ∃ K L : ZMod M → ℂ, PositiveKernel K ∧ PositiveKernel L ∧
          (∀ f, Multiplicative f → Three d Q R N δ K L f) ∧
          avg (fun x => ∫ ω, ‖Error N K L (F.value ω) x‖ ∂μ) ≤ ε := by
  obtain ⟨B,hb,ht⟩ := choose_plans.{u} ho he hδ
  refine ⟨B,hb,?_⟩
  intro M N hM hm hn Ω m μ hμ F
  obtain ⟨P,P',hb₁,hb₂,_,hg,ha⟩ := ht M N hm hn μ F
  have h₁ := Plan.fit_of hb₁ hm
  have h₂ := Plan.fit_of hb₂ hm
  refine ⟨P.Q,P.R,P.period,P.period_le.trans (P.size_le.trans hb₁),P.R_pos,hb₁,
    P.K M,P'.K M,P.prob h₁,P'.prob h₂,?_,ha⟩
  intro f hf
  have hs := P.structured h₁ hn hf
  have hl := (P'.structured h₂ hn hf).1
  refine ⟨split_three _ _ _ _,hs,hl,?_,?_,hg M h₂ N hn f hf⟩
  · intro x
    exact (norm_sub_le _ _).trans
      ((add_le_add (cut_bound hf.disk x) (hl x)).trans_eq (by norm_num))
  intro x
  exact (norm_sub_le _ _).trans ((add_le_add (hl x) (hs.1 x)).trans_eq (by norm_num))

end Pythagorean.Cube.FH

