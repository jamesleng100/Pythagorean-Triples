import Pythagorean.FHClean
import Pythagorean.FHSmallMass

/-!
# Densities of the sampling sets and their intersections
-/

noncomputable section

namespace Pythagorean.Cube.FH

open Filter Finset Sieve Concentration
open scoped Topology ComplexConjugate

open PrimeScale

namespace Sampling

def sample (K n : ℕ) := flag (smallPart K n ≤ K)
def count (K T n : ℕ) :=
  ∑ d ∈ Icc 1 T, flag (d ∣ n) * clean K (n/d)
def H (T : ℕ) := ∑ d ∈ Icc 1 T, 1/(d:ℝ)
def rate (K : ℕ) := proportion K * H K

theorem sample_bounds (K n : ℕ) : 0 ≤ sample K n ∧ sample K n ≤ 1 :=
  flag_bounds _

theorem sample_exact {K n d : ℕ} (hn : 0 < n) (hd : d ∈ Icc 1 K) :
    flag (d ∣ n) * clean K (n/d) = flag (smallPart K n = d) := by
  rw [clean,flag_mul]
  have h : d ∣ n ∧ (n/d).Coprime K.factorial ↔ smallPart K n = d := by
    obtain ⟨hd,hl⟩ := mem_Icc.mp hd
    constructor
    · rintro ⟨hh,hc⟩
      have he := small_part_mul hd (Nat.div_pos (Nat.le_of_dvd hn hh) hd) hc
      rwa [Nat.mul_div_cancel' hh,small_part_small hd hl] at he
    intro he
    rw [← he]
    exact ⟨small_part_dvd K n,small_part_coprime K hn⟩
  rw [h]

theorem sample_count (K : ℕ) {n : ℕ} (hn : 0 < n) : sample K n = count K K n := by
  unfold count
  rw [sum_congr rfl fun d hd => sample_exact hn hd]
  have hp := small_part_pos K hn
  by_cases h : smallPart K n ≤ K
  · rw [sum_eq_single_of_mem _ (mem_Icc.mpr ⟨hp,h⟩)]
    · simp [sample,flag,h]
    intro d _ hd
    simp [flag,Ne.symm hd]
  rw [sum_eq_zero]
  · simp [sample,flag,h]
  intro d hd
  have he : smallPart K n ≠ d := fun e => h (e.le.trans (mem_Icc.mp hd).2)
  simp [flag,he]

theorem many_count (K T : ℕ) {n : ℕ} (hn : 0 < n) :
    flag (smallPart K n ≤ T) ≤ count K T n := by
  have hb (d : ℕ) (_ : d ∈ Icc 1 T) :
      0 ≤ flag (d ∣ n) * clean K (n/d) :=
    mul_nonneg (flag_bounds _).1 (flag_bounds _).1
  by_cases h : smallPart K n ≤ T
  · refine le_trans ?_ (single_le_sum hb (mem_Icc.mpr ⟨small_part_pos K hn,h⟩))
    rw [clean,flag,flag,flag,if_pos h,if_pos (small_part_dvd K n),if_pos (small_part_coprime K hn),one_mul]
  simp only [flag,if_neg h]
  exact sum_nonneg hb

/-- A test which is unaffected by multiplication by a K!-unit can be read
on the short factor d. Only the terms d ≤ T are included. -/
theorem count_limit (K T : ℕ) (u : ℕ → ℝ)
    (hu : ∀ d r : ℕ, 0 < d → 0 < r → r.Coprime K.factorial → u (d*r) = u d) :
    Tendsto (fun X => mean X (fun n => count K T n * u n)) atTop
      (𝓝 (proportion K * ∑ d ∈ Icc 1 T, u d/d)) := by
  have he (X : ℝ) (hx : 0 < X) : mean X (fun n => count K T n * u n) =
      ∑ d ∈ Icc 1 T, mean (X/d) (clean K) * (u d/d) := by
    simp only [count,sum_mul,mul_assoc,PrimeScale.mean_sum]
    refine sum_congr rfl fun d hd => ?_
    have hp := (mem_Icc.mp hd).1
    rw [mean_multiple hx hp,show mean (X/d) (clean K) * (u d/d) =
      (1/(d:ℝ)) * (u d * mean (X/d) (clean K)) by ring,← PrimeScale.mean_mul (X/d) (u d)]
    apply congrArg (fun b : ℝ => (1/(d:ℝ))*b)
    unfold mean
    refine congrArg (· / (X/d)) (sum_congr rfl fun r hr => ?_)
    simp only [Nat.mul_div_cancel_left _ hp]
    by_cases hc : r.Coprime K.factorial
    · rw [hu d r hp (mem_Icc.mp hr).1 hc,mul_comm]
    simp [clean,flag,hc]
  rw [mul_sum]
  exact (tendsto_finsetSum _ (fun d hd => (scaled_mean K (mem_Icc.mp hd).1).mul_const
    (u d/d))).congr' ((eventually_gt_atTop 0).mono fun X hx => (he X hx).symm)

theorem sample_limit (K : ℕ) : Tendsto (fun X => mean X (sample K)) atTop (𝓝 (rate K)) := by
  have ht := count_limit K K (fun _ => 1) (fun _ _ _ _ _ => rfl)
  refine ht.congr fun X => ?_
  unfold mean
  exact congrArg (· / X) (sum_congr rfl fun n hn => by
    simp only [mul_one,sample_count K (mem_Icc.mp hn).1])

theorem joint_limit {K L : ℕ} (hl : K ≤ L) :
    Tendsto (fun X => mean X (fun n => sample L n * sample K n)) atTop
      (𝓝 (proportion L * ∑ d ∈ Icc 1 L, sample K d/d)) := by
  have h := count_limit L L (sample K) (fun d r hd hr hc => by
    simp only [sample,small_part_mul hd hr (Nat.Coprime.of_dvd_right (Nat.factorial_dvd_factorial hl) hc)])
  refine h.congr fun X => ?_
  unfold mean
  exact congrArg (· / X) (sum_congr rfl fun n hn => by simp only [sample_count L (mem_Icc.mp hn).1])

end Sampling

end Pythagorean.Cube.FH
