import Pythagorean.DiscreteDual
import Pythagorean.FiniteMean

/-!
# Orthogonality bounds for a finite list of quotient labels

Use Haar probability on the dual of the discrete group. This keeps all
labels distinct without first passing to a finite quotient.
-/

noncomputable section

namespace Pythagorean.Principal

open DiscreteDual MeasureTheory Concentration Finset
open scoped ComplexConjugate Classical

variable {G X : Type} [CommGroup G]

def wave (s : Finset X) (f : X → G) (ω : Ω G) := ∑ x ∈ s, value (f x) ω

theorem wave_norm (s : Finset X) (f : X → G) (ω : Ω G) : ‖wave s f ω‖ ≤ s.card := by
  refine (norm_sum_le _ _).trans_eq ?_
  simp [value,Circle.norm_coe]

theorem wave_continuous (s : Finset X) (f : X → G) : Continuous (wave s f) :=
  continuous_finsetSum _ fun _ _ => continuous_value _

theorem wave_re_integrable (s : Finset X) (f : X → G) :
    Integrable (fun ω => (wave s f ω).re) (haar G) :=
  (Complex.continuous_re.comp (wave_continuous s f)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem wave_re_integral (s : Finset X) (f : X → G) :
    (∫ ω, (wave s f ω).re ∂haar G) = ∑ x ∈ s, flag (f x = 1) := by
  have hi : Integrable (wave s f) (haar G) :=
    (wave_continuous s f).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine (show (∫ ω, (wave s f ω).re ∂haar G) = (∫ ω, wave s f ω ∂haar G).re from
    integral_re hi).trans ?_
  unfold wave
  rw [integral_finsetSum _ (fun x _ => integrable_value (f x)),Complex.re_sum]
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : f x = 1
  · simp [hx,value,flag,probReal_univ]
  rw [orthogonal hx,flag,if_neg hx,Complex.zero_re]

theorem wave_square (s : Finset X) (f : X → G) (ω : Ω G) :
    ‖wave s f ω‖^2 = ∑ x ∈ s, (wave s (fun y => f x / f y) ω).re := by
  have hv (a b : G) : value a ω * conj (value b ω) = value (a/b) ω := by
    rw [value,value,value,← Circle.coe_inv_eq_conj,← Circle.coe_mul,← div_eq_mul_inv,map_div]
  rw [show ‖wave s f ω‖^2 = (wave s f ω * conj (wave s f ω)).re by
    rw [Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]]
  simp only [wave,map_sum,sum_mul,mul_sum,hv,Complex.re_sum]
  exact sum_comm

theorem wave_square_integral (s : Finset X) (f : X → G) :
    (∫ ω, ‖wave s f ω‖^2 ∂haar G) = ∑ x ∈ s, ∑ y ∈ s, flag (f x = f y) := by
  simp_rw [wave_square]
  rw [integral_finsetSum _ (fun x _ => wave_re_integrable s (fun y => f x / f y))]
  simp only [wave_re_integral,div_eq_one]

end Pythagorean.Principal

