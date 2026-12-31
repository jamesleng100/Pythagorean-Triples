import Pythagorean.GridSlopes
import Pythagorean.DrawExchange

/-!
# A change of residues moves the first ratio by a bounded factor
-/

noncomputable section

namespace Pythagorean.Local

open Sieve Set

variable {s : Scales} {A B N : ℕ} {ho : B ≤ A}

theorem compare_draw (x : Grid.Square N) (j k : s.Draw) :
    ((s.grid j A B ho).shape x).n ≤ 2 * ((s.grid k A B ho).shape x).n := by
  let Q := Sieve.modulus s.Y
  let t := B*(N+1) + x.2.val + 1
  have ht : Q ≤ Q*t := Nat.le_mul_of_pos_right Q (by unfold t; omega)
  have hh : combine (s.residue j) < Q := combine_lt _
  change Q*t + combine (s.residue j) ≤ 2*(Q*t + combine (s.residue k))
  omega

theorem compare_first {x y : Param} (hm : x.m = y.m) (hn : x.n ≤ 2*y.n) :
    arch (legOne x) - arch (legOne y) ≤ Real.log 4 := by
  have hf : x.first ≤ 2 * y.first := by
    unfold Param.first
    rw [hm]
    exact (Nat.mul_le_mul_left _ hn).trans_eq (by ring)
  have ht : y.third ≤ 2 * x.third := by
    unfold Param.third
    rw [hm]
    nlinarith [y.sq_lt]
  have hb : x.first * y.third ≤ 4 * y.first * x.third :=
    (Nat.mul_le_mul hf ht).trans_eq (by ring)
  have hx : 0 < (x.third:ℝ) := by exact_mod_cast x.third_pos
  have hy : 0 < (y.third:ℝ) := by exact_mod_cast y.third_pos
  unfold arch
  rw [← Real.log_div (real_pos _).ne' (real_pos _).ne']
  apply Real.log_le_log (div_pos (real_pos _) (real_pos _))
  rw [div_le_iff₀ (real_pos _),real_first,real_first,← mul_div_assoc,div_le_div_iff₀ hx hy]
  exact_mod_cast hb

theorem nearby_draws (x : Grid.Square N) (j k : s.Draw) :
    arch (legOne ((s.grid j A B ho).shape x) / legOne ((s.grid k A B ho).shape x))
      ∈ Icc (-Real.log 4) (Real.log 4) := by
  rw [arch_div]
  have hu := compare_first (x := (s.grid j A B ho).shape x) (y := (s.grid k A B ho).shape x)
    rfl (compare_draw (ho := ho) x j k)
  have hv := compare_first (x := (s.grid k A B ho).shape x) (y := (s.grid j A B ho).shape x)
    rfl (compare_draw (ho := ho) x k j)
  exact ⟨by linarith,hu⟩

end Pythagorean.Local

