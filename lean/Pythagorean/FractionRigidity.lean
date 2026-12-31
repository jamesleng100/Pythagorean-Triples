import Pythagorean.ShortFraction

/-!
# Uniqueness of the ratios of the coefficients of a shortest fraction
-/

noncomputable section

namespace Pythagorean.Faces

open Finset

variable {E J : Type} [Field E] {A H : Subfield E} {x : E}

theorem lin_erase [DecidableEq J] (s : Finset J) (a v : J → E)
    {j : J} (hj : j ∈ s) (ha : a j = 0) :
    lin (s.erase j) a v = lin s a v := by
  unfold lin
  rw [← sum_erase_add _ _ hj,ha,zero_mul,add_zero]

theorem lin_sub_mul (s : Finset J) (a c v : J → E) (z : E) :
    lin s (fun i => c i - z*a i) v = lin s c v - z * lin s a v := by
  simp only [lin,sub_mul,sum_sub_distrib,mul_assoc,mul_sum]

namespace Short

variable (R : Short A H x)

def row (i : R.J) := R.u i - x * R.v i

theorem nondegenerate {c : R.J → E} (hc : RepresentsFraction A x R.u R.v R.s c)
    {j : R.J} (hj : j ∈ R.s) : c j ≠ 0 := by
  classical
  intro hz
  have hu : RepresentsFraction A x R.u R.v (R.s.erase j) c :=
    ⟨hc.1,by rw [lin_erase _ _ _ hj hz]; exact hc.2.1,
      by rw [lin_erase _ _ _ hj hz]; exact hc.2.2⟩
  exact (not_le.mpr (card_erase_lt_of_mem hj)) (R.shortest _ _ hu)

theorem rigid (d : R.J → E) (hd : ∀ i, d i ∈ A) (he : lin R.s d R.row = 0)
    {j : R.J} (hj : j ∈ R.s) (hz : d j = 0) :
    ∀ i ∈ R.s, d i = 0 := by
  have hv : lin R.s d R.v = 0 := by
    by_contra h
    exact R.nondegenerate ⟨hd,h,he⟩ hj hz
  intro i hi
  by_contra hn
  let z := R.c i / d i
  have ha : z ∈ A := A.div_mem (R.fraction.1 i) (hd i)
  have ht : RepresentsFraction A x R.u R.v R.s (fun l => R.c l - z*d l) := by
    refine ⟨fun l => A.sub_mem (R.fraction.1 l) (A.mul_mem ha (hd l)),?_,?_⟩
    · rw [lin_sub_mul,hv,mul_zero,sub_zero]
      exact R.fraction.2.1
    change lin R.s (fun l => R.c l - z*d l) R.row = 0
    rw [lin_sub_mul,he,mul_zero,sub_zero]
    exact R.fraction.2.2
  exact R.nondegenerate ht hi (by rw [show z = R.c i / d i from rfl,div_mul_cancel₀ _ hn,sub_self])

end Short

end Pythagorean.Faces

