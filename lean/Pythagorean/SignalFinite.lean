import Pythagorean.SignalPowers
import Pythagorean.SignalMoving
import Pythagorean.SignalAvoid

/-!
# The finite twists of a phase tending to one at each fixed prime
-/

noncomputable section

namespace Pythagorean.Signal

open Sieve Spectrum Filter Concentration
open scoped Topology

variable {ι : Type} {Q : ℕ} [NeZero Q]

theorem Data.trivial_twist (d : Signal.Data ι) (h : d.value 0 ≠ 0)
    {j : D →* (ZMod Q)ˣ} (hj : UnitLift j) (ξ : (ZMod Q)ˣ →* Circle)
    (he : d.χ = ξ.comp j) : ξ = 1 := by
  have hpow (p : ℕ) (_ : p.Prime) (_ : p ∉ d.bad) :
      (d.χ (posNat p))^(Fintype.card ((ZMod Q)ˣ)) = 1 := by
    rw [he,MonoidHom.comp_apply,← map_pow,← Nat.card_eq_fintype_card,pow_card_eq_one',map_one]
  have ht := d.constant_of_power Fintype.card_pos hpow
  have hf : (Set.range d.χ).Finite := by
    rw [he]
    exact (Set.finite_range ξ).subset (fun _ ⟨q,hq⟩ => ⟨j q,hq⟩)
  obtain ⟨ε,hε,hg⟩ := finite_gap hf
  have hh : 0 < ε * ‖d.value 0‖ := mul_pos hε (norm_pos_iff.mpr h)
  refine hj.unique (NeZero.pos _) ξ (d.sparse_deviation 0 hh) ?_
  intro p _ hp
  have hb := d.good 0 hp
  rw [Data.deviation,ht (0-Real.log p),← sub_one_mul,norm_mul] at hb
  have hx := hg _ (lt_of_mul_lt_mul_right hb (norm_nonneg _))
  rw [he] at hx
  exact hx

theorem cancel_nontrivial {d : PrimeScale.Data ι Circle} (hd : Coherent d 1)
    {ξ : (ZMod Q)ˣ →* Circle} (hξ : ξ ≠ 1) (a : ℕ) :
    Tendsto (fun i => average (d.N i)
      (fun n => (d.η i (posNat n):ℂ) * unitWave ξ a n)) d.P (𝓝 0) := by
  refine cancel_test hd ξ a ?_
  intro j hj D' he
  rw [one_mul] at he
  by_contra hh
  exact hξ (D'.trivial_twist hh hj ξ he)

end Pythagorean.Signal

