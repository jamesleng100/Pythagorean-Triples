import Pythagorean.EightLines
import Pythagorean.OrdinaryCriterion

/-!
# Eliminating the common norm in a genuine module equation
-/

noncomputable section

namespace Pythagorean.Gaussian

open Commuting Slot

def slot : Bool → Bool → Slot
  | false, false => x
  | false, true => y
  | true, false => minus
  | true, true => plus

theorem slot_injective {i j k l : Bool} (h : slot i j = slot k l) : i = k ∧ j = l := by
  cases i <;> cases j <;> cases k <;> cases l <;> simp_all [slot]

namespace Turn

variable {p q : ℕ} (t : Turn p) (u : Turn q) {z : Lattice} {N : ℕ}

theorem line_bounds (h : t.sector N z) (i : Slot) :
    0 < t.line i z ∧ t.line i z ≤ 2*(N:ℤ) := by
  obtain ⟨h₁,h₂,h₃⟩ := h
  cases i <;> simp only [line] <;> omega

variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] (η : D →* Rˣ)

def pairValue (i : Bool) (z : Lattice) :=
  η (t.input (slot i false) z) * η (t.input (slot i true) z)

def leg (p : ℕ) (η : D →* Rˣ) (i : Bool) :=
  (η (posNat p))⁻¹ * if i then 1 else η (posNat 2)

def limb (v w : M) (i : Bool) := if i then w else v

def legs (v w : M) (z : Lattice) :=
  ∑ i : Bool, ((leg p η i * t.pairValue η i z : Rˣ):R) • limb v w i

theorem leg_relation {a : Param} {v w r : M} (hh : location a = t.apply z)
    (he : FullEquation η v w r a) :
    t.legs η v w z + (η (radius z):R) • r = 0 := by
  obtain ⟨h₁,h₂,h₃⟩ := t.shape_product hh
  let d := η (posNat p)
  unfold FullEquation at he
  have hy := congrArg ((↑(d⁻¹):R) • ·) he
  have hz : d⁻¹ * η (posNat a.third) = η (radius z) := by
    rw [h₃,map_mul]
    exact inv_mul_cancel_left _ _
  simp only [smul_add,smul_zero,← mul_smul,← Units.val_mul,hz,h₁,h₂,map_mul] at hy
  rw [legs,Fintype.sum_bool]
  simp only [leg,pairValue,slot,limb,if_true,Bool.false_eq_true,if_false,mul_one]
  simpa only [d,mul_assoc,add_assoc,add_comm,add_left_comm] using hy

theorem cancel_radius {a b : Param} {v w r : M} (ha : location a = t.apply z)
    (hb : location b = u.apply z) (he : FullEquation η v w r a) (he' : FullEquation η v w r b) :
    t.legs η v w z = u.legs η v w z :=
  (eq_neg_of_add_eq_zero_left (t.leg_relation η ha he)).trans
    (eq_neg_of_add_eq_zero_left (u.leg_relation η hb he')).symm

end Turn

end Pythagorean.Gaussian

