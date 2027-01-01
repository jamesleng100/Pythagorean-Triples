import Pythagorean.HKModule

/-!
# A finite testing formulation of rank-one inverse theory
-/

noncomputable section

namespace Pythagorean.Cube.Scale

open Filter Finset Sieve Concentration
open scoped Topology ComplexConjugate

variable {S : Scale}

/-- Positive tolerances tending to zero. -/
def testLevel (n : ℕ) : ℝ := 1/((n:ℝ)+1)

theorem testLevel_pos (n : ℕ) : 0 < testLevel n := by unfold testLevel; positivity

theorem testLevel_small {ε : ℝ} (he : 0 < ε) : ∃ n, testLevel n < ε :=
  ((show Tendsto testLevel atTop (𝓝 0) from tendsto_one_div_add_atTop_nhds_zero_nat).eventually
    (gt_mem_nhds he)).exists

variable {M : ℕ} [NeZero M]

def derivative_test (d k l : ℕ) (p : ZMod M → Circle) : Prop :=
  ∀ h : ZMod M, ∀ g : ZMod M → ℂ, (∀ x, ‖g x‖ ≤ 1) → moment d g ≤ testLevel l →
    ‖cmean (fun x => g x * (↑(p (x+h) / p x) : ℂ))‖ ≤ testLevel k

abbrev TestList := ℕ × Finset (ℕ × ℕ)

def initial_tests (r : ℕ) (a : ℕ → ℕ) (m : ℕ) : TestList :=
  (r,(range m).image fun k => (k,a k))

/-- A collection of permissible finite tests that every proposed sequence
of input tolerances meets at some finite stage. -/
def Bar (B : Set TestList) := ∀ r a, ∃ m, initial_tests r a m ∈ B

def Meets (d : ℕ) (f : ZMod M → ℂ) (t : TestList) :=
  ∃ p : ZMod M → Circle, testLevel t.1 ≤ ‖cmean (fun x => f x * (p x:ℂ))‖ ∧
    ∀ j ∈ t.2, derivative_test d j.1 j.2 p

theorem meets_path (d : ℕ) (f : ZMod M → ℂ) (r : ℕ) (a : ℕ → ℕ) (m : ℕ) :
    Meets d f (initial_tests r a m) ↔
      ∃ p : ZMod M → Circle, testLevel r ≤ ‖cmean (fun x => f x * (p x:ℂ))‖ ∧
      ∀ k < m, derivative_test d k (a k) p := by
  simp only [Meets,initial_tests,Finset.forall_mem_image,mem_range]

/-- Only finite cyclic group tests appear in the conclusion. B is an
arbitrary stopping rule, encoded by its set of accepted finite lists.
The finite set L is fixed before the modulus and the bounded function. -/
def FiniteInverse : Prop :=
  ∀ d : ℕ, 0 < d → ∀ ε : ℝ, 0 < ε → ∀ B : Set TestList, Bar B →
    ∃ m : ℕ, ∃ L : Finset TestList, ∀ M : ℕ, ∀ [Fact M.Prime], m ≤ M →
      ∀ f : ZMod M → ℂ, (∀ x, ‖f x‖ ≤ 1) → ε ≤ moment (d+1) f →
        ∃ t ∈ L, t ∈ B ∧ Meets d f t

end Pythagorean.Cube.Scale
