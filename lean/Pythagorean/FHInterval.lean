import Pythagorean.FHMoving
import Pythagorean.HKChoose

/-!
# Restriction of a U²-uniform sequence to arbitrary prefixes
-/

noncomputable section

namespace Pythagorean.Cube.FH

open Filter Finset Sieve Concentration
open scoped Topology ComplexConjugate

variable {M : ℕ} [NeZero M] {ε : ℝ}

theorem large_at_zero (w : ZMod M → ℂ)
    (hw : ∀ n : ℕ, ‖w 0‖ - (n:ℝ) * (2/(M:ℝ)) ≤ ‖w n‖)
    (he : 0 < ε) (he' : ε ≤ 1) (hm : 8/ε ≤ (M:ℝ)) (hh : ε ≤ ‖w 0‖) :
    ε/8 * (ε/2)^2 ≤ avg (fun x => ‖w x‖^2) := by
  have hp : 0 < (M:ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
  let J := ⌊ε*M/4⌋₊
  have hu : (J:ℝ) ≤ ε*M/4 := Nat.floor_le (by positivity)
  have hl : ε/8*M ≤ (J:ℝ) := by
    rw [div_le_iff₀ he] at hm
    have ht : ε*M/4 < (J:ℝ)+1 := Nat.lt_floor_add_one _
    linarith
  have hj : J ≤ M := Nat.cast_le.mp (hu.trans (by nlinarith : ε*M/4 ≤ (M:ℝ)))
  let g (n : ℕ) := ‖w n‖^2
  have hg (n : ℕ) (hn : n ∈ Icc 1 J) : (ε/2)^2 ≤ g n := by
    have h₁ : (n:ℝ) ≤ ε*M/4 := (Nat.cast_le.mpr (mem_Icc.mp hn).2).trans hu
    have h₂ : (n:ℝ)*(2/M) ≤ ε/2 := by
      rw [← mul_div_assoc,div_le_iff₀ hp]
      linarith
    exact pow_le_pow_left₀ (half_pos he).le
      (show ε/2 ≤ ‖w n‖ from (by linarith : ε/2 ≤ ‖w 0‖ - (n:ℝ)*(2/M)).trans
        (hw n)) 2
  have ha : (∑ x : ZMod M, ‖w x‖^2) = ∑ n ∈ Icc 1 M, g n := by
    rw [← sum_place g]
    simp only [g,cast_place]
  rw [avg,ZMod.card,ha,le_div_iff₀ hp]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl hj)
    (fun n _ _ => show 0 ≤ g n from sq_nonneg _))
  refine le_trans ?_ (sum_le_sum hg)
  simp only [sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel]
  simpa only [mul_right_comm (ε/8)] using mul_le_mul_of_nonneg_right hl (sq_nonneg (ε/2))

theorem moving_large (H : ℕ) {f : ZMod M → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1)
    (he : 0 < ε) (he' : ε ≤ 1) (hm : 8/ε ≤ (M:ℝ)) (hh : ε ≤ ‖moving H f 0‖) :
    ε/8 * (ε/2)^2 ≤ avg (fun x => ‖moving H f x‖^2) :=
  large_at_zero _ (moving_shift hf H) he he' hm hh

theorem interval_cancel {S : Scale} {f : S.Arr} {H : ℕ → ℕ} (hf : Scale.Disk f)
    (hz : Scale.Null 1 f) (hh : ∀ i, H i ≤ S.M i) :
    Tendsto (fun i => part (S.M i) (H i) (fun n => f i n)) S.U (𝓝 0) := by
  have ha : (fun i => part (S.M i) (H i) (fun n => f i n)) =
      fun i => moving (H i) (f i) 0 := by simp [moving]
  rw [ha,tendsto_zero_iff_norm_tendsto_zero]
  by_contra hn
  obtain ⟨δ,hd,hd'⟩ := Scale.persistent (fun _ => norm_nonneg _) hn
  let ε := min δ 1
  have he : 0 < ε := lt_min hd one_pos
  have ht : Tendsto (fun i => (S.M i:ℝ)) S.U atTop := tendsto_natCast_atTop_atTop.comp S.grows
  have h₁ : 0 < (ε/8*(ε/2)^2)^2 := by positivity
  obtain ⟨i,hi,hm,hl⟩ := (hd'.and ((ht.eventually (eventually_ge_atTop (8/ε))).and
    (Tendsto.eventually hz (gt_mem_nhds h₁)))).exists
  have h₂ := moving_large (H i) (hf i) he (min_le_right _ _) hm ((min_le_left _ _).trans hi)
  exact hl.not_ge ((pow_le_pow_left₀ (by positivity) h₂ 2).trans (moving_variance (hh i) (f i)))

end Pythagorean.Cube.FH
