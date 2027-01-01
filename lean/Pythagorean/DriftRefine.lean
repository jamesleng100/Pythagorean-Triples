import Pythagorean.DriftTrial

/-!
# Expanding a periodic table at a finer modulus
-/

noncomputable section

namespace Pythagorean.Drift.Rect

open Gaussian Principal Finset Cube
open scoped Classical

variable {P Q : ℕ} {L : Eight → Lattice} {N : ℕ} {i : Eight}

def down (h : P ∣ Q) (s : Plane Q) : Plane P :=
  (ZMod.castHom h (ZMod P) s.1,ZMod.castHom h (ZMod P) s.2)

theorem down_reduce (h : P ∣ Q) (z : Lattice) : down h (reduce Q z) = reduce P z := by
  simp [down,reduce]

def table (h : P ∣ Q) (r : Plane P) (a : Lattice) (c : ZMod Q → ℂ) (s : Plane Q) : ℂ :=
  if down h s = r then c (project Q a s) else 0

theorem periodic_expansion [NeZero Q] (R : Rect) (L : Eight → Lattice) (N : ℕ)
    (h : P ∣ Q) (r : Plane P) (i : Eight) (c : ZMod Q → ℂ) (χ : Eight → Phase) :
    R.periodic L N r i c χ = ∑ s : Plane Q, table h r (L i) c s * R.trial L N s χ := by
  let g := fun z => table h r (L i) c (reduce Q z) * phaseProduct L χ z
  have he : R.periodic L N r i c χ = ∑ z ∈ R.cut L N, g z := by
    rw [periodic,part,sum_filter]
    refine sum_congr rfl fun z _ => ?_
    simp only [g,table,down_reduce,project_reduce,ite_mul,zero_mul]
  rw [he,← Residues.sum_classes (R.cut L N) (reduce Q) g]
  refine sum_congr rfl fun s _ => ?_
  rw [trial,part,mul_sum]
  refine sum_congr rfl fun z hz => ?_
  simp only [g,(mem_filter.mp hz).2]

theorem gap_identity [NeZero Q] (R : Rect) (L : Eight → Lattice) (N : ℕ)
    (h : P ∣ Q) (r : Plane P) (i : Eight) (c : ZMod Q → ℂ) (χ ψ : Eight → Phase) :
    R.gap L N r χ - (∑ s : Plane Q, table h r (L i) c s * R.gap L N s ψ) =
      ((R.trial L N r χ - R.periodic L N r i c ψ) -
        R.share L N * ((whole N).trial L N r χ - (whole N).periodic L N r i c ψ)) / (scale N:ℂ) := by
  simp only [gap,periodic_expansion _ _ _ h,← mul_div_assoc,← sum_div,
    mul_sub,sum_sub_distrib]
  have he : (∑ s : Plane Q, table h r (L i) c s *
      ((R.share L N:ℂ) * (whole N).trial L N s ψ)) =
      R.share L N * ∑ s : Plane Q, table h r (L i) c s * (whole N).trial L N s ψ := by
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  rw [he]
  ring

theorem gap_error [NeZero Q] (R : Rect) (h : P ∣ Q) (r : Plane P)
    {χ ψ : Eight → Phase} (he : ∀ j, j ≠ i → χ j = ψ j) (ho : ψ i = 1)
    (c : ZMod Q → ℂ) {ε : ℝ}
    (hw : ∀ S : Rect,
      ‖window L N (pinned i N (error N (χ i) c) χ) (fun b => indicator (S.tests r b))‖ <
        ε * scale N) :
    ‖R.gap L N r χ - ∑ s : Plane Q, table h r (L i) c s * R.gap L N s ψ‖ < 4*ε := by
  have hh (S : Rect) : ‖S.trial L N r χ - S.periodic L N r i c ψ‖ < 2 * (ε*scale N) := by
    have hx := hw S
    rw [window_error _ _ _ _ he ho,norm_div,show ‖(2:ℂ)‖ = 2 by norm_num,
      div_lt_iff₀' (by norm_num : (0:ℝ) < 2)] at hx
    exact hx
  rw [gap_identity R L N h,norm_div,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (scale_pos _),div_lt_iff₀ (scale_pos _)]
  refine (norm_sub_le _ _).trans_lt ?_
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (R.share_bound L N).1]
  have hu := (mul_le_of_le_one_left
    (norm_nonneg ((whole N).trial L N r χ - (whole N).periodic L N r i c ψ))
    (R.share_bound L N).2).trans_lt (hh (whole N))
  linarith only [hh R,hu]

end Pythagorean.Drift.Rect

