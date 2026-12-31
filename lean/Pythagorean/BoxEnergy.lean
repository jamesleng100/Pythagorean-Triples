import Pythagorean.RotationBox
import Pythagorean.RotationVariance

/-!
# The diagonal and off-diagonal parts of the rotated energy
-/

noncomputable section

namespace Pythagorean.Gaussian

open Concentration Filter Finset
open scoped Topology ComplexConjugate

def scale (N : ℕ) := ((N:ℝ)+1)^2

theorem scale_pos (N : ℕ) : 0 < scale N := by unfold scale; positivity

theorem scale_card (N : ℕ) : (Fintype.card (Grid.Square N):ℝ) = scale N := by
  simp [Grid.Square,scale,sq]

def cross (a b : ℂ) := (a * conj b).re

theorem cross_self (a : ℂ) : cross a a = ‖a‖^2 := by
  rw [cross,Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]

variable {I J : Type}

theorem sum_energy [Fintype I] (s : Finset J) (f : I → J → ℂ) :
    (∑ z ∈ s, ‖∑ i, f i z‖^2) = ∑ i, ∑ j, ∑ z ∈ s, cross (f i z) (f j z) := by
  have he (z) : ‖∑ i, f i z‖^2 = ∑ i, ∑ j, cross (f i z) (f j z) := by
    rw [← cross_self,cross,map_sum,sum_mul,Complex.re_sum]
    simp only [mul_sum,Complex.re_sum,cross]
  simp only [he]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

variable {p q N : ℕ} {s : Finset ℕ}

def mixed (N : ℕ) (F : Lattice → ℂ) (t : Turn p) (u : Turn q) :=
  ∑ z ∈ box N, cross (F (t.apply z)) (F (u.apply z))

theorem diagonal (t : Turn p) {F : Lattice → ℂ}
    (hs : Supported N F) (hb : ∀ z, ‖F z‖ ≤ 1) :
    mixed N F t t / scale N ≤ avg (fun x : Grid.Square N => t.dividesAt x) := by
  let g := fun z => ((‖F z‖^2:ℝ):ℂ)
  have hg : Supported N g := fun z hz => hs z (fun he => hz (by simp [g,he]))
  have he := congrArg Complex.re (turn_sum t hg)
  simp only [g,Complex.re_sum,← Complex.ofReal_mul,Complex.ofReal_re] at he
  rw [mixed,avg,scale_card]
  simp only [cross_self]
  rw [← he]
  refine div_le_div_of_nonneg_right (sum_le_sum fun x _ => ?_) (scale_pos _).le
  exact mul_le_of_le_one_right (flag_bounds _).1
    ((pow_le_pow_left₀ (norm_nonneg _) (hb _) 2).trans_eq (one_pow _))

def Decorrelation (F : ℕ → Lattice → ℂ) :=
  ∀ {p q : ℕ} (t : Turn p) (u : Turn q), p ≠ q →
    Tendsto (fun N => mixed N (F N) t u / scale N) atTop (𝓝 0)

def off (T : Family s) (F : ℕ → Lattice → ℂ) (N : ℕ) :=
  ∑ i : s, ∑ j : s, if i = j then 0 else mixed N (F N) (T i) (T j) / scale N

theorem off_diagonal (T : Family s) {F : ℕ → Lattice → ℂ} (hd : Decorrelation F) :
    Tendsto (off T F) atTop (𝓝 0) := by
  have he (i j : ↥s) : Tendsto (fun N =>
      if i = j then 0 else mixed N (F N) (T i) (T j) / scale N) atTop (𝓝 0) := by
    by_cases hi : i = j
    · simp only [if_pos hi]; exact tendsto_const_nhds
    simp only [if_neg hi]
    exact hd _ _ (fun h => hi (Subtype.ext h))
  have hh := tendsto_finsetSum univ (fun i _ =>
    tendsto_finsetSum univ (fun j _ => he i j))
  simp only [sum_const_zero] at hh
  exact hh

end Pythagorean.Gaussian

