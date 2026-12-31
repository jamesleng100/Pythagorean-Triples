import Pythagorean.SignalBessel
import Pythagorean.SignalConstant

/-!
# The two-point Gram kernel is exactly translation invariant

The same unimodular multiplier occurs at the two scales. It disappears
in the product, so no choice of limiting multipliers is required.
-/

noncomputable section

namespace Pythagorean.Signal

open Real Concentration
open scoped ComplexConjugate

theorem gram_bound {a b c d : ℂ} (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ 1) :
    ‖a * conj b - c * conj d‖ ≤ ‖a-c‖ + ‖b-d‖ := by
  have he : a * conj b - c * conj d = (a-c)*conj b + c*conj (b-d) := by
    rw [map_sub]
    ring
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul,RCLike.norm_conj,RCLike.norm_conj]
  exact add_le_add (mul_le_of_le_one_right (norm_nonneg _) hb)
    (mul_le_of_le_one_left (norm_nonneg _) hc)

theorem gram_scale (z : Circle) (x y : ℂ) :
    ((z:ℂ)*x) * conj ((z:ℂ)*y) = x * conj y := by
  rw [map_mul,mul_mul_mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,
    Circle.norm_coe,one_pow,Complex.ofReal_one,one_mul]

namespace Data

variable {ι : Type} (d : Signal.Data ι) (h : ℝ)

def gram (t : ℝ) := d.value (t+h) * conj (d.value t)

theorem gram_stable : Stable (d.gram h) := by
  constructor
  · intro s t
    refine (gram_bound (d.bound s) (d.bound (t+h))).trans ?_
    refine (add_le_add (d.distance (s+h) (t+h)) (d.distance s t)).trans ?_
    rw [add_sub_add_right_eq_sub]
    linarith
  intro t τ ht
  refine ((d.sparse_deviation (t+h) (half_pos ht)).union
    (d.sparse_deviation t (half_pos ht))).mono ?_
  intro p hp
  by_contra hn
  have h₁ := d.good (t+h) (τ := τ/2) (p := p) (fun he => hn (Or.inl he))
  have h₂ := d.good t (τ := τ/2) (p := p) (fun he => hn (Or.inr he))
  have hh := d.bound (t-log p)
  have hb : ‖(d.χ (posNat p):ℂ) * d.value (t-log p)‖ ≤ 1 := by
    rw [norm_mul,Circle.norm_coe,one_mul]
    exact hh
  have he := (gram_bound (a := (d.χ (posNat p):ℂ)*d.value (t+h-log p))
    (d := d.value t) hb (d.bound (t+h))).trans_lt
      ((add_lt_add h₁ h₂).trans_eq (add_halves τ))
  rw [gram_scale,show t+h-log p = t-log p+h by ring,norm_sub_rev] at he
  exact he.not_ge hp

theorem gram_eq (t : ℝ) :
    d.value (t+h) * conj (d.value t) = d.value h * conj (d.value 0) := by
  simpa only [gram,zero_add] using (d.gram_stable h).constant 0 t

end Data

end Pythagorean.Signal

