import Pythagorean.FHFejer

/-!
# The exact triangular multiplier, including the edge of its support
-/

noncomputable section

namespace Pythagorean.Cube

open Filter Finset
open scoped ComplexConjugate

namespace Fejer

variable {M : ℕ} [Fact M.Prime]

open Sieve Concentration
variable {Q W : ℕ}

theorem wave_test (hQ : (Q:ZMod M) ≠ 0) (hw : 2*W ≤ M) (a : ZMod M)
    (ha : 2*((Q:ZMod M)*a).val ≤ M) {i j : ℕ} (hi : i < W) (hj : j < W) :
    freq Q i j + a = 0 ↔ i + ((Q:ZMod M)*a).val = j := by
  have ht : freq Q i j + a = 0 ↔ (i:ZMod M) + Q*a = j := by
    rw [← show (freq Q i j + a) * (Q:ZMod M) = 0 ↔ freq Q i j + a = 0 by
      rw [mul_eq_zero,or_iff_left hQ],add_mul,freq,div_mul_cancel₀ _ hQ]
    rw [show (i:ZMod M)-j+a*Q = i+Q*a-j by ring,sub_eq_zero]
  rw [ht]
  have he : (↑(i + ((Q:ZMod M)*a).val) : ZMod M) = i + Q*a := by
    rw [Nat.cast_add,ZMod.natCast_zmod_val]
  rw [← he]
  constructor
  · intro h
    have hu : i + ((Q:ZMod M)*a).val < M := by omega
    simpa only [ZMod.val_natCast_of_lt hu,ZMod.val_natCast_of_lt (by omega : j < M)]
      using congrArg ZMod.val h
  exact fun h => congrArg Nat.cast h

theorem count_triangle (W k : ℕ) :
    (∑ i ∈ range W, ∑ j ∈ range W, if i+k = j then (1:ℂ) else 0) = ((W-k:ℕ):ℂ) := by
  have h : (range W).filter (fun i => i+k ∈ range W) = range (W-k) := by
    ext i
    simp only [mem_filter,mem_range]
    omega
  simp only [sum_ite_eq,← sum_filter,h,sum_const,card_range,nsmul_eq_mul,mul_one]

theorem multiplier_half (hQ : (Q:ZMod M) ≠ 0) (hw : 2*W ≤ M) (a : ZMod M)
    (ha : 2*((Q:ZMod M)*a).val ≤ M) :
    fourier (weight Q W) a = ((W-((Q:ZMod M)*a).val:ℕ):ℂ) / W := by
  rw [fourier_weight_sum,← count_triangle]
  apply congrArg (· / (W:ℂ))
  refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
  simp only [wave_test hQ hw a ha (mem_range.mp hi) (mem_range.mp hj)]

theorem multiplier (hQ : (Q:ZMod M) ≠ 0) (hw : 2*W ≤ M) (a : ZMod M) :
    fourier (weight Q W) a = ((W-length ((Q:ZMod M)*a):ℕ):ℂ) / W := by
  by_cases hz : (Q:ZMod M)*a = 0
  · rw [multiplier_half hQ hw a (by simp [hz]),length,hz,neg_zero,min_self]
  haveI : NeZero ((Q:ZMod M)*a) := ⟨hz⟩
  have hn := ZMod.val_neg_of_ne_zero ((Q:ZMod M)*a)
  by_cases h : 2*((Q:ZMod M)*a).val ≤ M
  · rw [multiplier_half hQ hw a h,length,min_eq_left (by omega)]
  have hl : 2*((Q:ZMod M)*(-a)).val ≤ M := by rw [mul_neg]; omega
  have he := congrArg (starRingEnd ℂ) (multiplier_half hQ hw (-a) hl)
  rw [fourier_weight_neg,starRingEnd_self_apply,map_div₀,map_natCast,map_natCast,mul_neg] at he
  rw [he,length,min_eq_right (by omega)]

theorem unit_mean (hQ : (Q:ZMod M) ≠ 0) (hw : 2*W ≤ M) (hp : 0 < W) :
    cmean (weight Q W : ZMod M → ℂ) = 1 := by
  have h := multiplier hQ hw 0
  simpa [fourier,wave,length,div_self (Nat.cast_ne_zero.mpr hp.ne' : (W:ℂ) ≠ 0)] using h

theorem unit_norm (hQ : (Q:ZMod M) ≠ 0) (hw : 2*W ≤ M) (hp : 0 < W) :
    avg (fun x : ZMod M => ‖weight Q W x‖) = 1 := by
  have h := congrArg Complex.re (unit_mean hQ hw hp)
  rw [re_mean,Complex.one_re] at h
  exact (avg_congr (fun x : ZMod M => show ‖weight Q W x‖ = (weight Q W x).re by
    conv => rhs; rw [weight_real,Complex.ofReal_re])).trans h

end Fejer
end Pythagorean.Cube
