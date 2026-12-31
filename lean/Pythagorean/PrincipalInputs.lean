import Pythagorean.PrincipalTree
import Pythagorean.PrincipalLines
import Pythagorean.OrdinaryAtom

/-!
# Analytic inputs to the principal-unit argument

The first test concerns a single coset. The second improves a
nonuniform atom bound and fixes a tuple of prefixes on a positive
portion of the actual solutions.
-/

noncomputable section

namespace Pythagorean.Principal

open Gaussian PrimeScale Filter Concentration Finset
open scoped Classical

abbrev Scheme := Tree Eight D

def inputs (L : Eight → Lattice) (z : Lattice) (i : Eight) := positive (dot (L i) z)

def portion (L : Eight → Lattice) (N : ℕ) (E : Set (Eight → D)) :=
  (∑ z ∈ box N, flag (Inside L N z ∧ inputs L z ∈ E)) / scale N

def weight (N : ℕ) (H : Subgroup D) (q : D) :=
  mean (↑(2*N : ℕ)) fun n => flag (Same H (posNat n) q)

def atoms (N : ℕ) (T : Scheme) (k : ℕ) (a : ℝ) :=
  ∀ i, ∃ q, a ≤ weight N (T.prefixAt k i) q

def fixedPart (L : Eight → Lattice) (N : ℕ) (T : Scheme) (k : ℕ) (E : Set (Eight → D))
    (a : ℝ) := ∃ u, a ≤ portion L N {x | x ∈ E ∧ T.agrees k x u}

def Determines (C : Set (Eight → D)) (i : Eight) (H : Subgroup D) :=
  ∀ x ∈ C, ∀ y ∈ C, (∀ j, j ≠ i → x j = y j) → Same H (x i) (y i)

def CosetAtoms : Prop :=
  ∀ L : Eight → Lattice, Separate L → ∀ δ : ℝ, 0 < δ → ∃ α : ℝ, 0 < α ∧
    ∀ᶠ N : ℕ in atTop, ∀ C : Set (Eight → D), Cosetal C → δ ≤ portion L N C →
      ∀ i H, Determines C i H → ∃ q, α ≤ weight N H q

def Improvement (models : Set Scheme) : Prop :=
  ∀ L : Eight → Lattice, Separate L → ∀ δ : ℝ, 0 < δ → ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧
    ∀ α : ℝ, 0 < α → ∃ τ : ℝ, 0 < τ ∧
      ∀ᶠ N : ℕ in atTop, ∀ T ∈ models, ∀ k, ∀ E ⊆ T.pass k,
        δ ≤ portion L N E → atoms N T k α → atoms N T k c ∧ fixedPart L N T k E τ

variable {L : Eight → Lattice} {N k : ℕ} {T : Scheme} {a b : ℝ}

theorem portion_mono (L : Eight → Lattice) (N : ℕ) {A B : Set (Eight → D)} (h : A ⊆ B) :
    portion L N A ≤ portion L N B := by
  refine div_le_div_of_nonneg_right (sum_le_sum fun z _ => ?_) (scale_pos N).le
  by_cases ha : Inside L N z ∧ inputs L z ∈ A
  · simp [flag,ha.1,ha.2,h ha.2]
  rw [flag,if_neg ha]
  exact (flag_bounds _).1

theorem atoms_start (T : Scheme) (hN : 0 < N) (ha : a ≤ 1) : atoms N T 0 a := by
  intro i
  refine ⟨1,ha.trans_eq ?_⟩
  have hh : (↑(2*N : ℕ) : ℝ) ≠ 0 := by positivity
  simp only [T.start,weight,Same,Subgroup.mem_top,flag,if_true,mean_const,
    Nat.floor_natCast,mul_one,div_self hh]

theorem atoms_mono (h : atoms N T k a) (hl : b ≤ a) : atoms N T k b := by
  intro i
  obtain ⟨q,hq⟩ := h i
  exact ⟨q,hl.trans hq⟩

end Pythagorean.Principal

