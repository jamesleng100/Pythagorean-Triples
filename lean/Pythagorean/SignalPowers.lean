import Pythagorean.SignalCharacter

/-!
# Fixed finite order of the limiting prime values rules out logarithmic drift
-/

noncomputable section

namespace Pythagorean.Signal

open Real Concentration

theorem power_difference {x y : ℂ} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (n : ℕ) :
    ‖x^n - y^n‖ ≤ n * ‖x-y‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,pow_succ,show x^n*x-y^n*y = x^n*(x-y)+(x^n-y^n)*y by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul,norm_pow,Nat.cast_succ,add_mul,one_mul,add_comm ((n:ℝ) * ‖x-y‖)]
    exact add_le_add (mul_le_of_le_one_left (norm_nonneg _)
      (pow_le_one₀ (norm_nonneg _) hx))
      ((mul_le_of_le_one_right (norm_nonneg _) hy).trans ih)

namespace Data

variable {ι : Type} (d : Signal.Data ι) {m : ℕ} (hm : 0 < m)
    (hf : ∀ p : ℕ, p.Prime → p ∉ d.bad → d.χ (posNat p)^m = 1)

def powerMean (m : ℕ) (t : ℝ) := d.value t ^ m / (m:ℂ)

include hm hf in
theorem stable_power : Stable (d.powerMean m) := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hb {x y : ℂ} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
      ‖x^m / (m:ℂ) - y^m / (m:ℂ)‖ ≤ ‖x-y‖ := by
    rw [← sub_div,norm_div,Complex.norm_natCast,div_le_iff₀' hm']
    exact power_difference hx hy m
  constructor
  · intro s t
    exact (hb (d.bound s) (d.bound t)).trans ((d.distance s t).trans
      (mul_le_mul_of_nonneg_right (by norm_num : (4:ℝ) ≤ 8) (abs_nonneg _)))
  intro t τ ht ε he
  obtain ⟨Y,hY⟩ := d.sparse_deviation t ht ε he
  refine ⟨Y,fun s hs => hY s fun p hp => ?_⟩
  obtain ⟨hpr,hb',hy⟩ := hs p hp
  refine ⟨hpr,?_,hy⟩
  by_cases hg : p ∈ d.bad
  · exact Or.inl hg
  refine Or.inr ⟨hg,?_⟩
  have hc : ‖(d.χ (posNat p):ℂ) * d.value (t-log p)‖ ≤ 1 := by
    rw [norm_mul,Circle.norm_coe,one_mul]
    exact d.bound _
  have hh := hb hc (d.bound t)
  have hu : (d.χ (posNat p):ℂ)^m = 1 := by
    rw [← Circle.coe_pow,hf _ hpr hg,Circle.coe_one]
  rw [mul_pow,hu,one_mul,norm_sub_rev] at hh
  exact le_trans hb' hh

theorem power_add (h : d.value 0 ≠ 0) (t : ℝ) (k : ℕ) :
    d.value (k*t) * d.value 0 ^ k = d.value t ^ k * d.value 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ,add_mul,one_mul,pow_succ,pow_succ]
    calc
      _ = (d.value (k*t+t)*d.value 0) * d.value 0 ^ k := by ring
      _ = d.value t * (d.value (k*t)*d.value 0 ^ k) := by rw [d.product_eq h]; ring
      _ = _ := by rw [ih]; ring

include hm hf in
theorem constant_of_power (t : ℝ) : d.value t = d.value 0 := by
  by_cases h : d.value 0 = 0
  · have he := d.norm_value t
    rw [h,norm_zero,norm_eq_zero] at he
    exact he.trans h.symm
  have hm' : (m:ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have he := (d.stable_power hm hf).constant 0 (t/m)
  unfold powerMean at he
  have he' := congrArg (fun z : ℂ => z*(m:ℂ)) he
  simp only [div_mul_cancel₀ _ hm'] at he'
  have hx := d.power_add h (t/m) m
  rw [he',show (m:ℝ)*(t/m) = t by field_simp,mul_comm _ (d.value 0)] at hx
  exact mul_right_cancel₀ (pow_ne_zero _ h) hx

end Data

end Pythagorean.Signal

