import Pythagorean.ScaleLaw
import Pythagorean.LabelEnergy

/-!
# Testing a moving atom by divisibility by a fixed prime
-/

noncomputable section

namespace Pythagorean.PrimeScale.Data

open Filter Real Finset Concentration
open scoped Topology

variable {ι G : Type} [CommGroup G] (d : Data ι G)

def value (p : ℕ) : ι → G := fun i => d.label i p

def deviation (t : ℝ) (p : ℕ) (v : ι → G) :=
  d.atom (t-log p) (v/d.value p) - d.atom t v

theorem tilt (t : ℝ) (v : ι → G) {p : ℕ} (hp : 0 < p) (i : ι) :
    mean (d.length t i) (fun n => flag (p ∣ n) * d.indicator v i n) =
      1/(p:ℝ) * d.mass (t-log p) (v/d.value p) i := by
  rw [mean_multiple (d.pos _ _) hp, mass, d.shift t hp]
  congr 1
  unfold mean
  refine congrArg (· / (d.length t i / p)) (sum_congr rfl fun n hn => ?_)
  have hn' : 0 < n := (mem_Icc.mp hn).1
  simp only [indicator,label,Pi.div_apply,value,posNat_mul hp hn',map_mul]
  rw [eq_div_iff_mul_eq',mul_comm]

theorem deviation_limit (t : ℝ) (v : ι → G) {p : ℕ} (hp : p.Prime) :
    Tendsto (fun i => mean (d.length t i) (fun n => centered p n * d.indicator v i n))
      d.P (𝓝 (1/(p:ℝ) * d.deviation t p v)) := by
  have h := ((d.converges (t-log p) (v/d.value p)).sub
    (d.converges t v)).const_mul (1/(p:ℝ))
  refine h.congr' (Eventually.of_forall fun i => ?_)
  simp only [centered,sub_mul,mean_sub,mean_mul,d.tilt t v hp.pos,mul_sub,mass]

theorem cross_limit (t : ℝ) (v : ℕ → ι → G) (c : ℕ → ℝ) {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) :
    Tendsto (fun i => (c p * c q * flag (v p i = v q i)) *
      mean (d.length t i) (fun n => centered p n * centered q n)) d.P
      (𝓝 (if p = q then c p * c p * variance p else 0)) := by
  have h := (centered_limit hp hq).comp (d.large t)
  by_cases he : p = q
  · subst q
    simp only [Function.comp_def,if_true] at h
    simpa only [flag,if_true,mul_one] using h.const_mul (c p * c p)
  simp only [if_neg he,Function.comp_def] at h ⊢
  have ht := h.norm.const_mul ‖c p * c q‖
  rw [norm_zero,mul_zero] at ht
  refine squeeze_zero_norm (fun i => ?_) ht
  · rw [norm_mul,norm_mul]
    have hh : ‖flag (v p i = v q i)‖ ≤ 1 := by
      rw [Real.norm_eq_abs,abs_of_nonneg (flag_bounds _).1]
      exact (flag_bounds _).2
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (norm_nonneg _) hh) (norm_nonneg _)

end Pythagorean.PrimeScale.Data

