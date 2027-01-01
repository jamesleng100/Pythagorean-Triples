import Pythagorean.FHEnvelope

/-!
# The finite Gram estimate on the common short interval
-/

noncomputable section

namespace Pythagorean.Cube.FH

open Filter Finset Sieve Concentration
open scoped Topology ComplexConjugate

open PrimeScale

namespace Sampling

variable {ι : Type} {I : Finset ι} {D : ℕ} {f : ℕ → ℂ} {δ : ℝ}

theorem align (z : ℂ) : ∃ a : ℂ, ‖a‖ ≤ 1 ∧ a*z = (‖z‖:ℂ) := by
  by_cases hz : z = 0
  · exact ⟨0,by simp,by simp [hz]⟩
  refine ⟨(‖z‖:ℂ)/z,?_,div_mul_cancel₀ _ hz⟩
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),
    div_self (norm_ne_zero_iff.mpr hz)]

def inner (D : ℕ) (u v : ℕ → ℂ) := part D D (fun d => u d * conj (v d))

theorem gram_sum (I : Finset ι) (D : ℕ) (u : ι → ℕ → ℂ) :
    (∑ d ∈ Icc 1 D, ‖∑ i ∈ I, u i d‖^2)/(D:ℝ) =
      ∑ i ∈ I, ∑ j ∈ I, (inner D (u i) (u j)).re := by
  have he (d : ℕ) : ‖∑ i ∈ I, u i d‖^2 =
      ∑ i ∈ I, ∑ j ∈ I, (u i d * conj (u j d)).re := by
    rw [← Gaussian.cross_self,Gaussian.cross,map_sum,sum_mul,Complex.re_sum]
    simp only [mul_sum,Complex.re_sum]
  simp only [he,inner,part,← Complex.ofReal_natCast,Complex.div_ofReal_re,Complex.re_sum]
  rw [sum_comm,sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm,sum_div]

theorem gram_estimate (hD : 0 < D) (hf : Multiplicative f) {u : ι → ℕ → ℂ}
    (hu : ∀ i ∈ I, ∀ d : ℕ, ‖u i d‖ ≤ 2)
    (he : 0 ≤ δ) (hc : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ‖inner D (u i) (u j)‖ ≤ δ) :
    (∑ i ∈ I, ‖part D D (fun d => f d * u i d)‖)^2 ≤ I.card * (4 + I.card * δ) := by
  classical
  choose a ha hz using fun i => align (part D D (fun d => f d * u i d))
  let v := fun i d => a i * u i d
  have hh : ((∑ i ∈ I, ‖part D D (fun d => f d * u i d)‖:ℝ):ℂ) =
      part D D (fun d => f d * ∑ i ∈ I, v i d) := by
    rw [Complex.ofReal_sum]
    simp_rw [← hz,part_mul]
    simp only [part,← sum_div,mul_sum,v]
    rw [sum_comm]
    refine congrArg (· / (D:ℂ)) (sum_congr rfl fun d _ => sum_congr rfl fun i _ => ?_)
    ring
  have hm := congrArg (fun z : ℂ => ‖z‖^2) hh
  simp only [Complex.norm_real,Real.norm_eq_abs,sq_abs] at hm
  rw [hm]
  refine (part_cauchy hD le_rfl _).trans ?_
  have hv (d : ℕ) (hd : d ∈ Icc 1 D) : ‖f d * ∑ i ∈ I, v i d‖^2 ≤ ‖∑ i ∈ I, v i d‖^2 := by
    rw [norm_mul]
    exact pow_le_pow_left₀ (by positivity)
      (mul_le_of_le_one_left (norm_nonneg _) (hf.disk d (mem_Icc.mp hd).1)) 2
  refine (div_le_div_of_nonneg_right (sum_le_sum hv) (by positivity : 0 ≤ (D:ℝ))).trans ?_
  rw [gram_sum]
  have hb (i) (hi : i ∈ I) (j) (hj : j ∈ I) :
      (inner D (v i) (v j)).re ≤ (if i = j then 4 else 0) + δ := by
    refine (Complex.re_le_norm _).trans ?_
    have ht : inner D (v i) (v j) = (a i*conj (a j)) * inner D (u i) (u j) := by
      rw [inner,inner,part_mul]
      apply congrArg (part D D)
      funext d
      simp only [v,map_mul]
      ring
    rw [ht,norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans ?_
    · rw [norm_mul,RCLike.norm_conj]
      exact mul_le_one₀ (ha _) (norm_nonneg _) (ha _)
    by_cases hij : i = j
    · rw [if_pos hij,hij,inner,part,norm_div,Complex.norm_natCast]
      refine le_trans ?_ (le_add_of_nonneg_right he)
      rw [div_le_iff₀ (by positivity : 0 < (D:ℝ))]
      refine (norm_sum_le _ _).trans ?_
      have h (d : ℕ) (_ : d ∈ Icc 1 D) : ‖u j d * conj (u j d)‖ ≤ 4 := by
        rw [norm_mul,RCLike.norm_conj,← sq]
        exact (pow_le_pow_left₀ (norm_nonneg _) (hu j hj d) 2).trans_eq (by norm_num)
      exact (sum_le_sum h).trans_eq (by simp [Nat.card_Icc,nsmul_eq_mul,mul_comm])
    rw [if_neg hij,zero_add]
    exact hc i hi j hj hij
  refine (sum_le_sum (s := I) (fun i hi => sum_le_sum (s := I) (hb i hi))).trans ?_
  have ht (i) (hi : i ∈ I) : ∑ j ∈ I, ((if i = j then 4 else 0:ℝ) + δ) =
      4 + I.card * δ := by
    rw [sum_add_distrib,sum_ite_eq]
    simp [hi,nsmul_eq_mul]
  rw [sum_congr rfl ht,sum_const,nsmul_eq_mul]

theorem row_sum (hD : 0 < D) (hf : Multiplicative f) {u : ι → ℕ → ℂ}
    (hu : ∀ i ∈ I, ∀ d : ℕ, ‖u i d‖ ≤ 2) (he : 0 < δ) (hl : 8 ≤ I.card * δ^2)
    (hc : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ‖inner D (u i) (u j)‖ ≤ δ^2/2) :
    (∑ i ∈ I, ‖part D D (fun d => f d * u i d)‖) ≤ I.card * δ := by
  have h := gram_estimate hD hf hu (by positivity) hc
  exact le_of_sq_le_sq (h.trans (by nlinarith only
    [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) I.card)])) (by positivity)

end Sampling

end Pythagorean.Cube.FH
