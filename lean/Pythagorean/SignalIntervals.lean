import Pythagorean.CubePrefixes
import Pythagorean.SignalLimit

/-!
# Interpolating between fixed and variable interval lengths
-/

noncomputable section

namespace Pythagorean.Signal

open Filter Finset Pythagorean.Cube
open scoped Topology

variable {ι : Type} {f : ℕ → ℂ} {d : PrimeScale.Data ι Circle}

theorem partial_step (hf : ∀ n, ‖f n‖ ≤ 2) {l m : ℕ} (hl : l ≤ m) :
    ‖partialSum f m - partialSum f l‖ ≤ 2*((m:ℝ)-l) := by
  have hs : Icc 1 l ⊆ Icc 1 m := Icc_subset_Icc le_rfl hl
  rw [partialSum,partialSum,← sum_sdiff_eq_sub hs]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun n _ => hf n).trans ?_)
  rw [sum_const,nsmul_eq_mul,card_sdiff_of_subset hs]
  simp only [Nat.card_Icc,Nat.add_sub_cancel]
  rw [Nat.cast_sub hl,mul_comm]

theorem partial_difference (hf : ∀ n, ‖f n‖ ≤ 2) (l m : ℕ) :
    ‖partialSum f m - partialSum f l‖ ≤ 2*|(m:ℝ)-l| := by
  rcases le_total l m with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h))]
    exact partial_step hf h
  rw [norm_sub_rev,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h))]
  exact partial_step hf h

theorem floor_error {N r : ℝ} (hn : 0 < N) (hr : 0 ≤ r) (m : ℕ) :
    |(m:ℝ) - ⌊r*N⌋₊| / N ≤ |m/N-r| + 1/N := by
  rw [show (m:ℝ)/N-r = (m-r*N)/N by field_simp,abs_div,abs_of_pos hn,← add_div]
  apply div_le_div_of_nonneg_right _ hn.le
  refine (abs_sub_le (m:ℝ) (r*N) _).trans (add_le_add le_rfl ?_)
  rw [abs_of_nonneg (sub_nonneg.mpr (Nat.floor_le (mul_nonneg hr hn.le)))]
  linarith [Nat.lt_floor_add_one (r*N)]

theorem partial_ratio {v : ι → ℕ → ℂ} (hv : ∀ i n, ‖v i n‖ ≤ 2)
    (hz : ∀ r : ℝ, 0 ≤ r → Tendsto (fun i => partialSum (v i) ⌊r*d.N i⌋₊ / (d.N i:ℂ))
      d.P (𝓝 0)) {m : ι → ℕ} {r : ℝ} (hr : 0 ≤ r)
    (hm : Tendsto (fun i => (m i:ℝ) / d.N i) d.P (𝓝 r)) :
    Tendsto (fun i => partialSum (v i) (m i) / (d.N i:ℂ)) d.P (𝓝 0) := by
  have he := ((hm.sub_const r).abs.add
    ((tendsto_const_nhds (x := (1:ℝ))).div_atTop d.unbounded)).const_mul 2
  rw [sub_self,abs_zero,add_zero,mul_zero] at he
  have hu : Tendsto (fun i => (partialSum (v i) (m i) - partialSum (v i) ⌊r*d.N i⌋₊) /
      (d.N i:ℂ)) d.P (𝓝 0) := by
    refine squeeze_zero_norm (fun i => ?_) he
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (d.positive i)]
    refine (div_le_div_of_nonneg_right (partial_difference (hv i) _ _) (d.positive i).le).trans ?_
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (floor_error (d.positive i) hr (m i)) (by norm_num)
  have hh := hu.add (hz r hr)
  simpa only [sub_div,sub_add_cancel,add_zero] using hh

end Pythagorean.Signal

