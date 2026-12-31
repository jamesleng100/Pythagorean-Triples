import Pythagorean.FaceEmbedding
import Pythagorean.RotationDensity

/-!
# A positive proportion on the plane lifts to a positive proportion in the cube
-/

noncomputable section

namespace Pythagorean.Faces

open Gaussian Finset Concentration Filter
open scoped Topology Classical

variable (L : Eight → Lattice) (E : ℕ → Lattice → Prop) {C : ℕ}

def lifted : Set (Sample Axes) :=
  {u | ∃ z : Lattice, E u.1 z ∧
    project L u.2 = (index L * z.1,index L * z.2)}

theorem lift_sum (h : Separate L)
    (hc : ∀ N (w : Lattice × Extra N), w.1 ∈ box N → lift L w ∈ cube Axes C N)
    (N : ℕ) :
    (∑ z ∈ box N, flag (E N z)) * ((N:ℝ)+1)^5 ≤
      ∑ x ∈ cube Axes C N, flag ((N,x) ∈ lifted L E) := by
  let b := box N ×ˢ (univ : Finset (Extra N))
  have hi : b.image (lift L) ⊆ cube Axes C N := by
    intro x hx
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hx
    exact hc N w (mem_product.mp hw).1
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hi (fun _ _ _ => (flag_bounds _).1))
  rw [sum_image (lift_injective L h N).injOn]
  have he : (∑ z ∈ box N, flag (E N z)) * ((N:ℝ)+1)^5 =
      ∑ w ∈ b, flag (E N w.1) := by
    rw [show b = box N ×ˢ (univ : Finset (Extra N)) from rfl,sum_product,sum_mul]
    refine sum_congr rfl fun z _ => ?_
    simp [Extra,nsmul_eq_mul,Fintype.card_fun,mul_comm]
  rw [he]
  refine sum_le_sum fun w _ => ?_
  by_cases hw : E N w.1
  · have hh : (N,lift L w) ∈ lifted L E := ⟨w.1,hw,reconstruct L w.1 (extend w.2)⟩
    rw [flag,flag,if_pos hw,if_pos hh]
  rw [flag,if_neg hw]
  exact (flag_bounds _).1

theorem thin_projection (h : Separate L) (ht : ∀ C, Thin C (lifted L E)) : vanishes E := by
  obtain ⟨C,hc⟩ := lift_bound L
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (ht C) ?_ ?_
  · exact fun _ => div_nonneg (sum_nonneg fun _ _ => (flag_bounds _).1) (scale_pos _).le
  intro N
  have he : total Axes N = scale N * ((N:ℝ)+1)^5 := by
    rw [total,show Fintype.card Axes = 7 by decide,scale,← pow_add]
  dsimp only
  rw [he,← mul_div_mul_right _ _ (show ((N:ℝ)+1)^5 ≠ 0 by positivity)]
  exact div_le_div_of_nonneg_right (lift_sum L E h hc N) (by have := scale_pos N; positivity)

end Pythagorean.Faces

