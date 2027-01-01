import Pythagorean.LocalWeights
import Pythagorean.CubeUniform

/-!
# A moving multiplicative phase times a periodic weight on the interval
-/

noncomputable section

namespace Pythagorean.Residues

open Gaussian Principal Finset Pythagorean.Cube Filter Sieve
open scoped Classical Topology

variable {ι : Type} {P : Ultrafilter ι} {N : ι → ℕ} {R : ℕ} [NeZero R]

def weightedInt (n : ℕ) (χ : D →* Circle) (w : ZMod R → ℂ) :=
  cmean fun m : Interval n => w (m.val:ZMod R) * (χ (posNat m.val):ℂ)

theorem weighted_int_sum (n : ℕ) (χ : D →* Circle) (w : ZMod R → ℂ) :
    weightedInt n χ w =
      ∑ a, w a * Signal.average (↑(2*n:ℕ)) (byResidue χ R a.val) := by
  rw [weightedInt,cmean,Finset.sum_coe_sort _ (fun m : ℕ => w (m:ZMod R) * (χ (posNat m):ℂ)),
    Fintype.card_coe]
  simp only [Signal.average,PrimeScale.interval,Nat.card_Icc,Nat.floor_natCast,
    Nat.add_sub_cancel,Complex.ofReal_natCast,← mul_div_assoc,← sum_div,mul_sum]
  rw [sum_comm (s := univ)]
  congr 1
  refine sum_congr rfl fun m _ => ?_
  rw [sum_eq_single_of_mem (m:ZMod R) (mem_univ _)]
  · simp only [byResidue,ZMod.val_natCast,if_true,phaseAt]
  intro a _ ha
  have hh : m%R ≠ a.val := by
    intro he
    have ht := congrArg (fun t : ℕ => (t:ZMod R)) he
    rw [← ZMod.val_natCast,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val] at ht
    exact ha ht.symm
  rw [byResidue,if_neg hh,mul_zero]

theorem modulated_interval (hn : ∀ k, 0 < N k) (ht : Tendsto N P atTop)
    (χ : ι → D →* Circle) (hχ : Signal.TendsOne (planeData P N hn ht χ))
    (w : ι → ZMod R → ℂ) (hw : ∀ k a, ‖w k a‖ ≤ 1) :
    Tendsto (fun k => weightedInt (N k) (χ k) (w k) -
      cmean (w k) * intervalMean (N k) (χ k)) P (𝓝 0) := by
  obtain ⟨c,hc,hm,hs⟩ := hχ.uniform
  simp_rw [weighted_int_sum]
  refine modulate hw fun a => ?_
  have hu := (hs R ⟨a.val,ZMod.val_lt _⟩ 0).sub ((hm 0).div_const (R:ℂ))
  rw [sub_self] at hu
  simpa only [Signal.classSum,PrimeScale.Data.length,planeData,Real.exp_zero,one_mul,
    interval_mean,ZMod.card] using hu

end Pythagorean.Residues

