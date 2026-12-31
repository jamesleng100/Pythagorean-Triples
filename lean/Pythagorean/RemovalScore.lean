import Pythagorean.RemovalFreeze
import Pythagorean.RemovalLaw

/-!
# Passing a finite linear combination of internal tests to the limit
-/

noncomputable section

namespace Pythagorean.Removal

open Set MeasureTheory Filter Concentration
open scoped Topology

variable {X Y : Type} [Fintype Y]

def residual (U : Set X) (t : Finset ℝ) (A : ℝ → Set X) (x : X) :=
  flag (x ∈ U) - ∑ r ∈ t, r * flag (x ∈ A r)

theorem average_score (i : Y → X) (U : Set X) (t : Finset ℝ) (A : ℝ → Set X) (V : Set X) :
    avg (fun y => residual U t A (i y) * flag (i y ∈ V)) =
      avg (fun y => flag (i y ∈ U ∩ V)) -
        ∑ r ∈ t, r * avg (fun y => flag (i y ∈ A r ∩ V)) := by
  simp only [residual,sub_mul,Finset.sum_mul,mul_assoc,flag_mul,mem_inter_iff]
  rw [avg_sub,avg_sum t (fun r y => r * flag (i y ∈ A r ∧ i y ∈ V))]
  simp only [avg_mul]

variable {Z : ℕ → Type} [∀ n, Fintype (Z n)] {i : ∀ n, Z n → X}
    {P : Ultrafilter ℕ} {μ : Measure (Ultrafilter X)}

theorem Law.score_limit (h : Law P i μ)
    (U : Set X) (t : Finset ℝ) (A : ℝ → Set X) (V : Set X) :
    Tendsto (fun n => avg (fun y => residual U t A (i n y) * flag (i n y ∈ V))) P
      (𝓝 (score μ (stone U) t (fun r => stone (A r)) (stone V))) := by
  simp only [average_score,score,← stone_inter]
  exact (h _).sub (tendsto_finsetSum t fun r _ => (h _).const_mul r)

end Pythagorean.Removal

