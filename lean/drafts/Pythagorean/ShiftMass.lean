import Pythagorean.ShiftQuiet

/-!
# The normalized convolution of the empirical kernel is an average of shifts
-/

noncomputable section

namespace Pythagorean.Cube

open Sieve Concentration Finset Filter
open scoped Topology ComplexConjugate

namespace Shift

variable {I : Type} [Fintype I] [Nonempty I] {N M : ℕ} [NeZero M]

def mass (M : ℕ) (b : I → ℕ) (x : ZMod M) :=
  (M:ℂ) * cmean fun i => if x = (b i:ZMod M) then (1:ℂ) else 0

theorem point_mass (hN : N < M) (χ : D →* Circle) (x : ZMod M) (a : ℕ) :
    (∑ n ∈ Icc 1 N, phaseAt χ n * (if x-(n:ZMod M) = (a:ZMod M) then (1:ℂ) else 0)) =
      pad N M χ (x-a) := by
  have h (n : ℕ) (hn : n ∈ Icc 1 N) :
      x-(n:ZMod M) = (a:ZMod M) ↔ n = (x-a).val := by
    rw [sub_eq_iff_eq_add',← sub_eq_iff_eq_add]
    constructor
    · intro he
      rw [he,ZMod.val_natCast_of_lt ((mem_Icc.mp hn).2.trans_lt hN)]
    intro he
    rw [he,ZMod.natCast_zmod_val]
  unfold pad
  refine Eq.trans (b := ∑ n ∈ Icc 1 N,
      if n = (x-a).val then phaseAt χ n else 0) ?_ ?_
  · exact sum_congr rfl fun n hn => by rw [h n hn,mul_ite,mul_one,mul_zero]
  rw [Finset.sum_ite_eq']

theorem average_mass (hN : N < M) (χ : D →* Circle) (x : ZMod M) (b : I → ℕ) :
    smooth N (mass M b) (phaseAt χ) x = cmean fun i => pad N M χ (x-b i) := by
  let g (n : ℕ) (i : I) := phaseAt χ n *
    (if x-(n:ZMod M) = (b i:ZMod M) then (1:ℂ) else 0)
  have he (n : ℕ) : phaseAt χ n * mass M b (x-n) = (M:ℂ) * cmean (g n) := by
    unfold mass g
    rw [Sieve.mean_mul,mul_left_comm]
  have hz : (M:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  simp_rw [smooth,he]
  rw [← mul_sum,mul_div_cancel_left₀ _ hz,sum_mean]
  exact congrArg cmean (funext fun i => point_mass hN χ x (b i))

theorem mass_norm (hN : N < M) (χ : D →* Circle) (x : ZMod M) (b : I → ℕ) :
    ‖smooth N (mass M b) (phaseAt χ) x‖ ≤ 1 := by
  rw [average_mass hN]
  refine Sieve.mean_bound fun _ => ?_
  unfold pad
  split
  · exact (Circle.norm_coe _).le
  simp

end Shift
end Pythagorean.Cube

