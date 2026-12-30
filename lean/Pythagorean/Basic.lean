import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# The colouring problem and Euclid's parametrization

The domain of a colouring is ℕ. Its value at zero is never tested.
This is the arithmetic part of Theorem 1.1 of the simplified paper.
-/

namespace Pythagorean

/-- A solution over the positive integers. -/
def Triple (x y z : ℕ) : Prop :=
  0 < x ∧ 0 < y ∧ 0 < z ∧ x ^ 2 + y ^ 2 = z ^ 2

def Same {α β : Type*} (C : α → β) (x y z : α) : Prop :=
  C x = C y ∧ C y = C z

def HasTriple {β : Type*} (C : ℕ → β) : Prop :=
  ∃ x y z : ℕ, Triple x y z ∧ Same C x y z

/-- The full target. Quantification includes arbitrarily large palettes. -/
def PartitionRegular : Prop :=
  ∀ r : ℕ, ∀ C : ℕ → Fin r, HasTriple C

structure Param where
  m : ℕ
  n : ℕ
  hn : 0 < n
  hnm : n < m

namespace Param

def first (p : Param) := 2 * p.m * p.n
def second (p : Param) := p.m ^ 2 - p.n ^ 2
def third (p : Param) := p.m ^ 2 + p.n ^ 2

variable (p : Param)

theorem first_pos : 0 < p.first := by
  have hn := p.hn
  have hm := lt_trans hn p.hnm
  unfold first
  positivity

theorem sq_lt : p.n ^ 2 < p.m ^ 2 := by
  have hn := p.hn
  have h := p.hnm
  nlinarith

theorem second_pos : 0 < p.second := Nat.sub_pos_of_lt p.sq_lt

theorem third_pos : 0 < p.third := by
  have hn := p.hn
  unfold third
  positivity

/-- The subtraction here really is truncated subtraction on naturals. -/
theorem identity : p.first ^ 2 + p.second ^ 2 = p.third ^ 2 := by
  have addback : p.second + p.n ^ 2 = p.m ^ 2 := Nat.sub_add_cancel p.sq_lt.le
  calc
    p.first ^ 2 + p.second ^ 2 =
        4 * (p.m ^ 2) * p.n ^ 2 + p.second ^ 2 := by unfold first; ring
    _ = p.third ^ 2 := by
      unfold third
      rw [← addback]
      ring

theorem triple : Triple p.first p.second p.third :=
  ⟨p.first_pos, p.second_pos, p.third_pos, p.identity⟩

end Param

theorem Triple.scale {x y z k : ℕ} (h : Triple x y z) (hk : 0 < k) :
    Triple (k*x) (k*y) (k*z) := by
  obtain ⟨hx, hy, hz, eq⟩ := h
  refine ⟨Nat.mul_pos hk hx, Nat.mul_pos hk hy, Nat.mul_pos hk hz, ?_⟩
  rw [mul_pow, mul_pow, mul_pow, ← mul_add, eq]

theorem hasTriple_of_param {β : Type*} {C : ℕ → β} (p : Param) (k : ℕ) (hk : 0 < k)
    (h : Same C (k*p.first) (k*p.second) (k*p.third)) : HasTriple C :=
  ⟨_, _, _, p.triple.scale hk, h⟩

/-- A rational rescaling is enough to parametrize every positive triple.
    No primitivity or parity assumption is required. -/
theorem Triple.parametrize {x y z : ℕ} (h : Triple x y z) :
    ∃ (p : Param) (k : ℕ), 0 < k ∧
      p.first = k*x ∧ p.second = k*y ∧ p.third = k*z := by
  obtain ⟨hx, hy, hz, eq⟩ := h
  have h₁ : x < z := by nlinarith
  let p : Param := ⟨z+y, x, hx, by omega⟩
  refine ⟨p, 2*(z+y), by positivity, rfl, ?_, ?_⟩
  · change (z+y)^2 - x^2 = 2*(z+y)*y
    have : (z+y)^2 = 2*(z+y)*y + x^2 := by nlinarith
    rw [this, Nat.add_sub_cancel]
  · change (z+y)^2 + x^2 = 2*(z+y)*z
    nlinarith

theorem one_colour (C : ℕ → Fin 1) : HasTriple C :=
  ⟨3, 4, 5, by unfold Triple; decide, Subsingleton.elim _ _, Subsingleton.elim _ _⟩

end Pythagorean
