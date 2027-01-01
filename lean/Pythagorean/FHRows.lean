import Pythagorean.FHSampleVariance
import Pythagorean.FHBuckets

/-!
# Reordering a sampled multiplicative sum by the cofactor with no small primes
-/

noncomputable section

namespace Pythagorean.Cube.FH

open Filter Finset Sieve Concentration
open scoped Topology ComplexConjugate

open PrimeScale

namespace Sampling

variable {K N d r : ℕ} {f v : ℕ → ℂ}

theorem by_divisor (K N : ℕ) (hd : 0 < d) (u : ℕ → ℂ) :
    (∑ n ∈ Icc 1 N, ((flag (d ∣ n)*clean K (n/d):ℝ):ℂ)*u n) =
      ∑ r ∈ Icc 1 (N/d), (clean K r:ℂ)*u (d*r) := by
  have hi : Function.Injective (d * ·) := fun _ _ h => Nat.eq_of_mul_eq_mul_left hd h
  simp only [Complex.ofReal_mul,flag,apply_ite Complex.ofReal,Complex.ofReal_one,
    Complex.ofReal_zero,ite_mul,one_mul,zero_mul,← sum_filter,divisor_set N hd,
    sum_image hi.injOn,Nat.mul_div_cancel_left _ hd]

theorem by_cofactor (K N : ℕ) (u : ℕ → ℂ) :
    sampled K N u = part N N (fun r =>
      (clean K r:ℂ) * ∑ d ∈ Icc 1 (size K N r), u (d*r)) := by
  unfold sampled part
  apply congrArg (· / (N:ℂ))
  calc
    _ = ∑ d ∈ Icc 1 K, ∑ r ∈ Icc 1 (N/d), (clean K r:ℂ)*u (d*r) := by
      rw [sum_congr rfl (fun d hd => (by_divisor K N (mem_Icc.mp hd).1 u).symm),sum_comm]
      refine sum_congr rfl fun n hn => ?_
      simp only [sample_count K (mem_Icc.mp hn).1,count,Complex.ofReal_sum,sum_mul]
    _ = ∑ d ∈ Icc 1 K, ∑ r ∈ Icc 1 N, if d*r ≤ N then (clean K r:ℂ)*u (d*r) else 0 := by
      refine sum_congr rfl fun d hd => ?_
      rw [← sum_filter]
      congr 1
      ext r
      simp only [mem_filter,mem_Icc,Nat.le_div_iff_mul_le (mem_Icc.mp hd).1,mul_comm r d]
      exact ⟨fun h => ⟨⟨h.1,(Nat.le_mul_of_pos_left _ (mem_Icc.mp hd).1).trans h.2⟩,h.2⟩,
        fun h => ⟨h.1.1,h.2⟩⟩
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun r hr => ?_
      rw [← sum_filter,mul_sum]
      congr 1
      ext d
      simp only [mem_filter,mem_Icc,size,le_min_iff,Nat.le_div_iff_mul_le (mem_Icc.mp hr).1,
        and_assoc]

theorem sampling_id (K N : ℕ) (hf : Multiplicative f) (v : ℕ → ℂ) :
    sampled K N (fun n => f n * v n) = part N N (fun r =>
      (clean K r:ℂ) * f r * ∑ d ∈ Icc 1 (size K N r), f d * v (r*d)) := by
  rw [by_cofactor,part,part]
  refine congrArg (· / (N:ℂ)) (sum_congr rfl fun r hr => ?_)
  by_cases hc : r.Coprime K.factorial
  · simp only [mul_sum]
    refine sum_congr rfl fun d hd => ?_
    have hp := mem_Icc.mp hd
    have hl : d ≤ K := (le_min_iff.mp hp.2).1
    have hcd := Nat.Coprime.of_dvd_right (Nat.dvd_factorial hp.1 hl) hc
    rw [mul_comm d r,hf.mul r d (mem_Icc.mp hr).1 hp.1 hcd]
    ring
  simp [clean,flag,hc]

theorem size_mem (hk : 0 < K) (hr : r ∈ Icc 1 N) :
    size K N r ∈ Icc 1 K := by
  obtain ⟨ha,hb⟩ := mem_Icc.mp hr
  exact mem_Icc.mpr ⟨le_min hk (Nat.div_pos hb ha),min_le_left _ _⟩

def row (D r : ℕ) (f v : ℕ → ℂ) :=
  part D D (fun d => f d * v (r*d))

theorem slice_norm (hk : 0 < K) (hr : r ∈ Icc 1 N) (hf : Multiplicative f) (v : ℕ → ℂ) :
    ‖(clean K r:ℂ) * f r * ∑ d ∈ Icc 1 (size K N r), f d * v (r*d)‖ ≤
      clean K r * size K N r * ‖row (size K N r) r f v‖ := by
  have hc : 0 ≤ clean K r := (flag_bounds _).1
  have hp : 0 < size K N r := (mem_Icc.mp (size_mem hk hr)).1
  rw [row,part,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hc,
    norm_div,Complex.norm_natCast,mul_assoc (clean K r) (size K N r:ℝ),mul_div_cancel₀ _ (by positivity)]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hc (hf.disk r (mem_Icc.mp hr).1))
    (norm_nonneg _)

end Sampling

end Pythagorean.Cube.FH
