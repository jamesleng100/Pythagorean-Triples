import Pythagorean.BandRows

/-!
# Size comparison when one entry of a pair of rows is free
-/

noncomputable section

namespace Pythagorean.Bands

open Gaussian Infinitesimal Finset
open scoped Classical

def contrast (s t : ℝ) (v : Four → ℝ) :=
  evalRow s (v (false,false)) (v (false,true)) -
  evalRow t (v (true,false)) (v (true,true))

def weight (s t : ℝ) (j : Four) : ℝ :=
  if j.1 then (if j.2 then t-1 else -t) else (if j.2 then 1-s else s)

def Safe (c s t : ℝ) := c ≤ s ∧ c ≤ 1-s ∧ c ≤ t ∧ c ≤ 1-t

variable {c s t ε r M : ℝ} {v w : Four → ℝ} {k : Four}

theorem contrast_sum (s t : ℝ) (v : Four → ℝ) (a : ℝ) :
    contrast s t v = ∑ j, weight s t j * (v j - a) := by
  simp only [contrast,evalRow,Fintype.sum_prod_type,Fintype.sum_bool,weight,
    Bool.false_eq_true,if_false,if_true]
  ring

theorem Safe.bounds (h : Safe c s t) (hc : 0 < c) (j : Four) :
    c ≤ |weight s t j| ∧ |weight s t j| ≤ 1 := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h
  rcases j with ⟨b,d⟩
  cases b <;> cases d <;> simp [weight,abs_of_nonneg (hc.le.trans h₁),
    abs_of_nonneg (hc.le.trans h₂),abs_of_nonneg (hc.le.trans h₃),
    abs_of_nonpos (show t-1 ≤ 0 by linarith)] <;> constructor <;> linarith

theorem width_nonneg (v : Four → ℝ) : 0 ≤ width v := by
  unfold width rowSize
  positivity

theorem near_entry (v : Four → ℝ) (j : Four) :
    |v j - v (true,true)| ≤ width v := by
  have h₁ := abs_nonneg (v (false,false) - v (false,true))
  have h₂ := abs_nonneg (v (true,false) - v (true,true))
  have h₃ := abs_nonneg (v (false,true) - v (true,true))
  have h₄ := abs_sub_le (v (false,false)) (v (false,true)) (v (true,true))
  rcases j with ⟨b,d⟩
  cases b <;> cases d <;> simp only [width,rowSize,sub_self,abs_zero] <;> linarith

theorem control_entry (hc : 0 < c) (h : Safe c s t)
    (hM : 0 ≤ M) (he : ∀ j, j ≠ k → |v j-r| ≤ M) (j : Four) :
    c * |v j-r| ≤ |contrast s t v| + 3*M := by
  have hb (i : Four) (hi : i ≠ k) : |weight s t i * (v i-r)| ≤ M := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (h.bounds hc i).2).trans (he i hi)
  refine (mul_le_mul_of_nonneg_right (h.bounds hc j).1 (abs_nonneg _)).trans ?_
  rw [← abs_mul]
  by_cases hj : j = k
  · subst j
    let f := fun i => weight s t i * (v i-r)
    have hsum : |∑ i ∈ univ.erase k, f i| ≤ 3*M := by
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun _ => M)
        (fun i hi => hb i (mem_erase.mp hi).1)).trans ?_)
      rw [sum_const,nsmul_eq_mul,card_erase_of_mem (mem_univ _),card_univ]
      norm_num [Four,Fintype.card_prod]
    have hsub : f k = contrast s t v - ∑ i ∈ univ.erase k, f i := by
      rw [eq_sub_iff_add_eq,add_sum_erase _ f (mem_univ k),contrast_sum s t v r]
    change |f k| ≤ _
    rw [hsub]
    exact (abs_sub _ _).trans (add_le_add le_rfl hsum)
  linarith only [hb j hj,hM,abs_nonneg (contrast s t v)]

theorem compare_widths (hc : 0 < c) (h : Safe c s t) (he : 12 * ε ≤ c)
    (hfit : |contrast s t v| ≤ ε * width v)
    (hd : ∀ j, j ≠ k → |v j - w j| ≤ 16 * width w) :
    width v ≤ (612/c) * width w := by
  let a := w (true,true)
  have hw := width_nonneg w
  have hb (j : Four) (hj : j ≠ k) : |v j - a| ≤ 17 * width w := by
    refine (abs_sub_le _ (w j) _).trans ?_
    unfold a
    linarith only [hd j hj,near_entry w j]
  have hp := control_entry hc h (by positivity : 0 ≤ 17 * width w) hb
  have hh (i j : Four) :
      c * |v i-v j| ≤ 2*(|contrast s t v| + 3*(17*width w)) := by
    refine (mul_le_mul_of_nonneg_left (abs_sub_le _ a _) hc.le).trans ?_
    rw [abs_sub_comm a (v j),mul_add,two_mul]
    exact add_le_add (hp i) (hp j)
  have hu : c * width v ≤ 6*(|contrast s t v| + 3*(17*width w)) := by
    change c * (|v (false,false)-v (false,true)| + |v (true,false)-v (true,true)| +
      |v (false,true)-v (true,true)|) ≤ _
    linarith only [hh (false,false) (false,true),hh (true,false) (true,true),hh (false,true) (true,true)]
  rw [div_mul_eq_mul_div,le_div_iff₀ hc]
  linarith only [hu,hfit,mul_le_mul_of_nonneg_right he (width_nonneg v)]

end Pythagorean.Bands

