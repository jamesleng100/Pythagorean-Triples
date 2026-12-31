import Pythagorean.SignalMoving
import Pythagorean.CubeCancellation

/-!
# Cancellation on residue classes, including nonunits
-/

noncomputable section

namespace Pythagorean.Signal

open Sieve Filter Finset Spectrum Pythagorean.Cube
open scoped Topology Classical

variable {ι : Type} {d : PrimeScale.Data ι Circle} {χ : D →* Circle}

theorem moving_cancel (hd : Coherent d χ) (hn : ¬ Pretends χ)
    (Q : ℕ) (hQ : 0 < Q) (a : ℕ) :
    Tendsto (fun i => average (d.N i) (byResidue (d.η i) Q a)) d.P (𝓝 0) := by
  by_cases ha : a < Q
  · letI : NeZero Q := ⟨hQ.ne'⟩
    have : Finite ((ZMod Q)ˣ →* Circle) := finite_dual _
    let _ := Fintype.ofFinite ((ZMod Q)ˣ →* Circle)
    have ht := tendsto_finsetSum univ fun ξ _ => twisted_cancel hd hn
      (Q := Q) ξ a
    rw [sum_const_zero] at ht
    refine ht.congr' (Eventually.of_forall fun i => ?_)
    simp only [average,← sum_div]
    rw [sum_comm]
    refine congrArg (· / (d.N i:ℂ)) (sum_congr rfl fun n _ => ?_)
    rw [← mul_sum,unitWave_sum ha]
    by_cases he : n%Q = a <;> simp [he,byResidue,phaseAt]
  have hx (n : ℕ) : n%Q ≠ a := (lt_of_lt_of_le (Nat.mod_lt n hQ) (not_lt.mp ha)).ne
  simp only [average,byResidue,if_neg (hx _),sum_const_zero,zero_div]
  exact tendsto_const_nhds

theorem residue_means : ResidueMeans := by
  intro χ hn Q hQ a
  rw [tendsto_iff_ultrafilter]
  intro P hp
  let d : PrimeScale.Data ℕ Circle :=
    { P := P
      N := fun n => (↑(max n 1 : ℕ) : ℝ)
      positive := fun n => Nat.cast_pos.mpr (by omega)
      unbounded := (tendsto_atTop_mono
        (fun n => Nat.cast_le.mpr (le_max_left n 1))
        tendsto_natCast_atTop_atTop).mono_left hp
      η := fun _ => χ }
  have hc : Coherent d χ := by
    refine ⟨∅,?_,fun _ _ _ => tendsto_const_nhds⟩
    intro ε he
    refine ⟨0,fun s hs => ?_⟩
    have ht : s = ∅ := eq_empty_iff_forall_notMem.mpr fun p hm => (hs p hm).2.1
    simpa [ht] using he
  refine (moving_cancel hc hn Q hQ a).congr' ?_
  filter_upwards [(eventually_ge_atTop 1).filter_mono hp] with n h
  simp only [d,average,PrimeScale.interval,max_eq_left h,Nat.floor_natCast,
    Complex.ofReal_natCast,partialSum]

end Pythagorean.Signal

