import Pythagorean.PairedError
import Pythagorean.PrincipalLines
import Pythagorean.LinearCancellation

/-!
# Reduction of three analytic inputs to linear forms
-/

noncomputable section

namespace Pythagorean

open Sieve Commuting Infinitesimal Filter Successive Labels
open scoped Classical Topology

namespace Gaussian

open Concentration Finset

theorem vanishes_cover {I : Type} [Fintype I] {E : ℕ → Lattice → Prop}
    (A : I → ℕ → Lattice → Prop) (ha : ∀ i, vanishes (A i))
    (h : ∀ᶠ N : ℕ in atTop, ∀ z, E N z → ∃ i, A i N z) : vanishes E := by
  unfold vanishes at ha ⊢
  have hh := tendsto_finsetSum univ (fun i _ => ha i)
  rw [sum_const_zero] at hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh ?_ ?_
  · filter_upwards with N
    exact div_nonneg (sum_nonneg fun _ _ => (flag_bounds _).1) (scale_pos _).le
  filter_upwards [h] with N hn
  dsimp only
  rw [← sum_div,sum_comm (s := univ)]
  refine div_le_div_of_nonneg_right (sum_le_sum fun z _ => ?_) (scale_pos _).le
  by_cases he : E N z
  · obtain ⟨i,hi⟩ := hn z he
    refine le_trans ?_ (single_le_sum (f := fun j => flag (A j N z))
      (fun _ _ => (flag_bounds _).1) (mem_univ i))
    simp [flag,he,hi]
  rw [flag,if_neg he]
  exact sum_nonneg fun _ _ => (flag_bounds _).1

def AdditiveLines : Prop :=
  ∀ {p q} (t : Turn p) (u : Turn q), p ≠ q →
    ∀ (l : ℕ) (U : ℕ → D → ℝ), (∀ N, bounded (U N) l) →
    ∀ (c c' : ℕ → Bool → ℝ),
    vanishes (fun N => closeRows t u (U N) (c N) (c' N) N)

theorem additive_of_lines (h : AdditiveLines) : AdditiveEstimate := by
  intro l U a b hU
  choose d hd using fun N => enumerate_errors (hU N)
  let E := fun N => approx (U N) (a N) (b N) (tolerance N)
  apply neglect_of_pairs E
  intro p q t u hne
  let c := fun p (j : Choices l) N => offsets p (U N) (a N) (b N) (d N) j
  apply vanishes_cover (fun j : Choices l × Choices l => fun N =>
    closeRows t u (U N) (c p j.1 N) (c q j.2 N) N)
  · exact fun j => h t u hne l U hU (c p j.1) (c q j.2)
  filter_upwards [eventually_ge_atTop 3] with N hn z hz
  exact coupled t u (a := a N) (b := b N) hn (hd N) hz

end Gaussian

open Gaussian

theorem partitionRegular_of_linear {P : Ultrafilter Five} {w : ℕ → Weights}
    (hp : (P : Filter Five) ≤ five) (ha : LinearCancellation)
    (hs₁ : ∀ p : ℕ, ∀ [Fact p.Prime], ScalarProblem (1 : D →* (ZMod p)ˣ) weights P)
    (hs₂ : ScalarProblem square weights P)
    (hu₁ : ∀ p : ℕ, ∀ [Fact p.Prime], PrincipalLines (ZMod p))
    (hu₂ : PrincipalLines ℚ) (had : AdditiveLines)
    (hr : RepresentationProblem w weights P) : PartitionRegular :=
  partitionRegular_of_ordinary hp (fixed_of_linear ha) hs₁ hs₂
    (fun p _ => ordinary_of_lines (K := ZMod p) (hu₁ p))
    (ordinary_of_lines (K := ℚ) hu₂) (additive_of_lines had) hr

end Pythagorean

