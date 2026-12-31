import Pythagorean.PrincipalWindows
import Pythagorean.PrincipalKernel

/-!
# The normalization for a mixture over local data
-/

noncomputable section

namespace Pythagorean.Principal

open Gaussian Concentration Finset
open scoped Classical

structure Windows (L : Eight → Lattice) (N C : ℕ) (δ : ℝ) where
  pos : 0 < C
  points : Fin C → Finset Lattice
  miss : (∑ z ∈ sample L N, flag (¬∃ r, z ∈ points r)) ≤ δ/8 * scale N
  small : ∀ r, ((points r).card:ℝ) ≤ (4 + δ/8)*scale N / C

namespace Windows

variable {L : Eight → Lattice} {N C : ℕ} {δ : ℝ} (W : Windows L N C δ)

theorem estimate (hd : 0 < δ) (E : Lattice → Prop) :
    (∑ z ∈ sample L N, flag (E z)) ≤
      (4 * avg (fun r => rate (W.points r) E) + δ/4) * scale N := by
  let a := fun r => rate (W.points r) E
  have : Nonempty (Fin C) := ⟨⟨0,W.pos⟩⟩
  have ha : avg a ≤ 1 := avg_le (fun r => rate_le _ _)
  have hh : (∑ r, ∑ z ∈ W.points r, flag (E z)) ≤
      (4+δ/8)*scale N*avg a := by
    refine le_trans (b := ∑ r, ((4+δ/8)*scale N/C)*a r) (sum_le_sum ?_) ?_
    · intro r _
      rw [rate_count]
      exact mul_le_mul_of_nonneg_right (W.small r) (rate_nonneg _ _)
    rw [← mul_sum,avg,Fintype.card_fin,div_mul_eq_mul_div,mul_div_assoc]
  refine (window_cover (sample L N) W.points E).trans ((add_le_add W.miss hh).trans ?_)
  have hp := mul_le_mul_of_nonneg_left ha
    (mul_nonneg (show 0 ≤ δ/8 by positivity) (scale_pos N).le)
  change _ ≤ (4 * avg a + δ/4) * scale N
  linarith only [hp]

theorem mixture (hd : 0 < δ) (T : Scheme) (k : ℕ) (A : Set (Eight → T.LabelsAt k))
    (a : Fin C → ℝ)
    (h : ∀ r, rate (W.points r) (fun z => T.labels k (inputs L z) ∈ A) ≤ a r) :
    portion L N (T.labels k ⁻¹' A) ≤ 4 * avg a + δ/4 := by
  apply le_of_mul_le_mul_right _ (scale_pos N)
  rw [region_count]
  exact (W.estimate hd (fun z => T.labels k (inputs L z) ∈ A)).trans
    (mul_le_mul_of_nonneg_right
      (add_le_add (mul_le_mul_of_nonneg_left (avg_mono h) (by norm_num)) le_rfl) (scale_pos _).le)

end Windows

end Pythagorean.Principal

