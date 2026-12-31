import Pythagorean.Unitary
import Pythagorean.Mean

/-!
# Finite real linear combinations of the action
-/

noncomputable section

namespace Pythagorean.Spectrum

open Finset

structure Polynomial where
  I : Type
  s : Finset I
  q : I → D
  a : I → ℝ

namespace Polynomial

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (f g : Polynomial) (S : Unitary V)

def apply (v : V) : V := ∑ i ∈ f.s, f.a i • S.T (f.q i) v

def sub : Polynomial where
  I := f.I ⊕ g.I
  s := f.s.disjSum g.s
  q := Sum.elim f.q g.q
  a := Sum.elim f.a (-g.a)

def mul : Polynomial where
  I := f.I × g.I
  s := f.s ×ˢ g.s
  q j := f.q j.1 * g.q j.2
  a j := f.a j.1 * g.a j.2

theorem apply_sub (v : V) : (f.sub g).apply S v = f.apply S v - g.apply S v := by
  simp [apply,sub,sum_disjSum,sub_eq_add_neg]

theorem apply_mul (v : V) : (f.mul g).apply S v = f.apply S (g.apply S v) := by
  simp only [apply,mul,sum_product,S.mul,map_sum,map_smul,Finset.smul_sum,mul_smul]

def average (w : Weights) (r : Param → D) : Polynomial :=
  ⟨Param,w.shapes,r,fun p => (w.mass p).toReal⟩

theorem apply_difference (v w : V) :
    f.apply S (v-w) = f.apply S v - f.apply S w := by
  simp only [apply,map_sub,smul_sub,sum_sub_distrib]

theorem bound (w : Weights) (r : Param → D) (v : V) :
    ‖(average w r).apply S v‖ ≤ ‖v‖ := by
  refine (norm_sum_le _ _).trans ?_
  simp only [average,norm_smul,LinearIsometry.norm_map,Real.norm_eq_abs,
    abs_of_nonneg ENNReal.toReal_nonneg,← sum_mul,Weights.sum_toReal,one_mul]
  exact le_rfl

theorem difference_bound (w : Weights) (r : Param → D) (v v' : V) :
    ‖(average w r).apply S v - (average w r).apply S v'‖ ≤ ‖v-v'‖ := by
  rw [← apply_difference]
  exact bound S w r _

end Polynomial

end Pythagorean.Spectrum
