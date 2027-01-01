import Pythagorean.LocalBad
import Pythagorean.PrincipalMixture

/-!
# Keeping the cells on which the error is small relative to the cell size
-/

noncomputable section

namespace Pythagorean.Residues

open Gaussian Principal Finset Concentration Pythagorean.Cube
open scoped Classical

variable {Q N : ℕ} {L : Eight → Lattice} {E : Finset ℕ} {ε ρ δ : ℝ}

def good (L : Eight → Lattice) (E : Finset ℕ) (r : Plane Q) (N : ℕ) (ε ρ : ℝ) :=
  ε * scale N + 2 * charge L E r N ≤ ρ/2 * (points L r N).card

def keep (L : Eight → Lattice) (E : Finset ℕ) (r : Plane Q) (N : ℕ) (ε ρ : ℝ) :=
  if good L E r N ε ρ then points L r N else ∅

variable [NeZero Q]

abbrev count (Q : ℕ) [NeZero Q] := Fintype.card (Plane Q)

def index (Q : ℕ) [NeZero Q] : Fin (count Q) ≃ Plane Q := (Fintype.equivFin _).symm

def missedAt (L : Eight → Lattice) (E : Finset ℕ) (Q N : ℕ) [NeZero Q] (ε ρ : ℝ)
    (z : Lattice) := ¬ ∃ i : Fin (count Q), z ∈ keep L E (index Q i) N ε ρ

theorem per_cell (hr : 0 < ρ) (he : 0 ≤ ε) (L : Eight → Lattice) (E : Finset ℕ)
    (r : Plane Q) (N : ℕ) :
    ρ/2 * (∑ z ∈ points L r N, flag (missedAt L E Q N ε ρ z)) ≤
      ε*scale N + 2*charge L E r N := by
  by_cases h : good L E r N ε ρ
  · have hm (z) (hz : z ∈ points L r N) : flag (missedAt L E Q N ε ρ z) = 0 := by
      exact if_neg (fun ht => ht ⟨(index Q).symm r,by simpa [keep,h] using hz⟩)
    rw [sum_eq_zero hm,mul_zero]
    have hc : 0 ≤ charge L E r N := sum_nonneg fun _ _ => (flag_bounds _).1
    exact add_nonneg (mul_nonneg he (scale_pos _).le) (by positivity)
  refine le_trans (b := ρ/2 * (points L r N).card) ?_ (le_of_not_ge h)
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [flag_count]
  exact Nat.cast_le.mpr (card_filter_le _ _)

theorem missed (hr : 0 < ρ) (he : 0 ≤ ε)
    (hc : (count Q:ℝ)*ε ≤ δ*ρ/32)
    (hb : 2 * (∑ z ∈ sample L N, flag (bad L E z)) ≤ δ*ρ/32 * scale N) :
    (∑ z ∈ sample L N, flag (missedAt L E Q N ε ρ z)) ≤ δ/8 * scale N := by
  have hu := sum_le_sum (s := univ) fun r : Plane Q => fun _ => per_cell hr he L E r N
  rw [← mul_sum,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← mul_sum,bad_sum] at hu
  apply le_of_mul_le_mul_left _ (show 0 < ρ/2 by positivity)
  rw [← sum_classes (sample L N) (reduce Q) (fun z => flag (missedAt L E Q N ε ρ z))]
  refine hu.trans ?_
  rw [← mul_assoc]
  exact (add_le_add (mul_le_mul_of_nonneg_right hc (scale_pos _).le) hb).trans_eq (by ring)

theorem keep_small (hd : 0 < δ)
    (hm : ∀ r : Plane Q, mass L r N ≤ (4+δ/8) / count Q)
    (E : Finset ℕ) (ε ρ : ℝ) (r : Plane Q) :
    ((keep L E r N ε ρ).card:ℝ) ≤ (4+δ/8)*scale N / count Q := by
  have hh := (div_le_iff₀ (scale_pos N)).mp (hm r)
  rw [div_mul_eq_mul_div] at hh
  rw [keep]
  split
  · exact hh
  rw [card_empty,Nat.cast_zero]
  exact (Nat.cast_nonneg _).trans hh

def to_windows (hd : 0 < δ) (hr : 0 < ρ) (he : 0 ≤ ε)
    (hc : (count Q:ℝ)*ε ≤ δ*ρ/32)
    (hb : 2 * (∑ z ∈ sample L N, flag (bad L E z)) ≤ δ*ρ/32 * scale N)
    (hm : ∀ r : Plane Q, mass L r N ≤ (4+δ/8) / count Q) :
    Windows L N (count Q) δ where
  pos := Fintype.card_pos
  points i := keep L E (index Q i) N ε ρ
  miss := missed hr he hc hb
  small i := keep_small hd hm E ε ρ (index Q i)

end Pythagorean.Residues

