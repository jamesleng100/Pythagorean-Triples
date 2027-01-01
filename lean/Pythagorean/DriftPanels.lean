import Pythagorean.DriftCover
import Pythagorean.DriftSide

/-!
# Every finite set of rays has a neighbourhood of arbitrarily low cost
-/

noncomputable section

namespace Pythagorean.Drift

open Gaussian Principal Finset Filter Metric
open scoped Classical

variable {M N : ℕ} {δ : ℝ} {z : Lattice} {L : Eight → Lattice}

theorem Rect.find_panel (hM : 0 < M) (hn : M ≤ N) (hp : 0 < (z.1:ℝ))
    (hz : (z.1:ℝ) ≤ N) (r : ℝ) (hr : ray z ∈ ball r (1/M)) :
    ∃ j : Fin (M+1), (Rect.panel r ((N:ℝ)/M) j.val).contains z := by
  let d := (N:ℝ)/M
  have hm : 0 < (M:ℝ) := by exact_mod_cast hM
  have hd : 0 < d := by unfold d; have := hM.trans_le hn; positivity
  have hu : (z.1:ℝ)/d ≤ M := by
    rw [div_le_iff₀ hd,show (M:ℝ)*d = N from mul_div_cancel₀ _ hm.ne']
    exact hz
  let j := ⌊(z.1:ℝ)/d⌋₊
  have hj : (j:ℝ) ≤ (z.1:ℝ)/d := Nat.floor_le (by positivity)
  have hj' : j ≤ M := by exact_mod_cast hj.trans hu
  refine ⟨⟨j,Nat.lt_succ_of_le hj'⟩,?_⟩
  have hx := (le_div_iff₀ hd).mp hj
  have hy := (div_lt_iff₀ hd).mp (show (z.1:ℝ)/d < (j:ℝ)+1 from Nat.lt_floor_add_one _)
  rw [add_mul,one_mul] at hy
  have he : |(z.2:ℝ) - r*(j*d)| ≤ (|r|+1)*d := by
    rw [show (z.2:ℝ) - r*(j*d) = (ray z - r)*z.1 + r*(z.1-j*d) by
      unfold ray; field_simp; ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_of_pos hp,abs_of_nonneg (sub_nonneg.mpr hx)]
    rw [mem_ball,Real.dist_eq] at hr
    have h₁ := mul_le_mul hr.le hz hp.le (by positivity)
    have h₂ := mul_le_mul_of_nonneg_left (show (z.1:ℝ)-j*d ≤ d by linarith) (abs_nonneg r)
    rw [show (1:ℝ)/M*N = d by unfold d; ring] at h₁
    linarith only [h₁,h₂]
  rw [Rect.panel,Rect.member]
  exact ⟨⟨hx,hy.le⟩,by linarith [(abs_le.mp he).1],by linarith [(abs_le.mp he).2]⟩

theorem Rect.panel_cost (L : Eight → Lattice) (r : ℝ) (hM : 0 < M) (hn : M ≤ N)
    (hc : 4*(2*(|r|+1)+1) ≤ δ*M) (hδ : 0 < δ) :
    (∑ j : Fin (M+1), (((Rect.panel r ((N:ℝ)/M) j.val).cut L N).card:ℝ)) ≤ δ * scale N := by
  let d := (N:ℝ)/M
  have hm : 0 < (M:ℝ) := by exact_mod_cast hM
  have hm' : 1 ≤ (M:ℝ) := by exact_mod_cast hM
  have hd : 1 ≤ d := (one_le_div hm).mpr (by exact_mod_cast hn)
  refine (sum_le_sum (s := univ) (fun j : Fin (M+1) => fun _ => Rect.ray_bound L N r d hd j.val)).trans ?_
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,Nat.cast_add,Nat.cast_one]
  calc
    _ ≤ 2*(M:ℝ)*(2*(2*(|r|+1)+1)*d^2) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = 4*(2*(|r|+1)+1) * (M*d^2) := by ring
    _ ≤ δ*M * (M*d^2) := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = δ*N^2 := by unfold d; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) 2) hδ.le

theorem Cover.ray_open (L : Eight → Lattice) (r : ℝ) (hδ : 0 < δ) :
    ∃ U : Set ℝ, IsOpen U ∧ r ∈ U ∧ Cover L δ U := by
  obtain ⟨M,hM⟩ := exists_nat_gt (4*(2*(|r|+1)+1)/δ)
  have hm : 0 < M := by exact_mod_cast (show 0 < (M:ℝ) from lt_trans (by positivity) hM)
  have hc : 4*(2*(|r|+1)+1) ≤ δ*M := by
    rw [mul_comm δ]
    exact ((div_lt_iff₀ hδ).mp hM).le
  refine ⟨ball r (1/M),isOpen_ball,mem_ball_self (by positivity),Fin (M+1),
    inferInstance,fun j N => Rect.panel r ((N:ℝ)/M) j.val,?_⟩
  filter_upwards [eventually_ge_atTop M] with N hn
  refine ⟨Rect.panel_cost L r hm hn hc hδ,fun z hz hp hr => ?_⟩
  have hu : (z.1:ℝ) ≤ N := by
    exact_mod_cast (mem_Icc.mp (mem_product.mp (mem_filter.mp hz).1).1).2
  obtain ⟨j,hj⟩ := Rect.find_panel hm hn hp hu r hr
  exact ⟨j,mem_filter.mpr ⟨hz,hj⟩⟩

theorem Cover.finite_open (L : Eight → Lattice) {E : Set ℝ} (he : E.Finite) (hδ : 0 < δ) :
    ∃ U : Set ℝ, IsOpen U ∧ E ⊆ U ∧ Cover L δ U := by
  induction E,he using Set.Finite.induction_on generalizing δ with
  | empty => exact ⟨∅,isOpen_empty,Set.Subset.rfl,Cover.empty _ hδ.le⟩
  | @insert r E _ _ ih =>
    obtain ⟨A,ha,h₁,h₂⟩ := Cover.ray_open L r (half_pos hδ)
    obtain ⟨B,hb,h₃,h₄⟩ := ih (half_pos hδ)
    exact ⟨A ∪ B,ha.union hb,Set.insert_subset (Or.inl h₁) (h₃.trans Set.subset_union_right),
      by simpa only [add_halves] using h₂.union h₄⟩

end Pythagorean.Drift

