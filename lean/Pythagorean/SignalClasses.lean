import Pythagorean.SignalMean
import Pythagorean.CubePrefixes

/-!
# All invertible residue classes have the same limiting mean
-/

noncomputable section

namespace Pythagorean.Signal

open Filter Finset Sieve Spectrum Pythagorean.Cube
open scoped Topology Classical

variable {ι : Type} {d : PrimeScale.Data ι Circle} {Q : ℕ} [NeZero Q]

def classSum (d : PrimeScale.Data ι Circle) (Q a : ℕ) (t : ℝ) (i : ι) :=
  average (d.length t i) (byResidue (d.η i) Q a)

def twistSum (d : PrimeScale.Data ι Circle) (ξ : (ZMod Q)ˣ →* Circle)
    (a : ℕ) (t : ℝ) (i : ι) :=
  average (d.length t i) fun n => phaseAt (d.η i) n * unitWave ξ a n

theorem classSum_expansion [Fintype ((ZMod Q)ˣ →* Circle)] (a : Fin Q) (t : ℝ) (i : ι) :
    classSum d Q a t i = ∑ ξ : (ZMod Q)ˣ →* Circle, twistSum d ξ a t i := by
  simp only [classSum,twistSum,average,← sum_div]
  rw [sum_comm (s := univ)]
  refine congrArg (· / (d.length t i:ℂ)) (sum_congr rfl fun n _ => ?_)
  rw [← mul_sum,unitWave_sum a.isLt]
  by_cases he : n%Q = a.val <;> simp [he,byResidue]

theorem principal_equal {a b : ℕ} (ha : a.Coprime Q) (hb : b.Coprime Q) (n : ℕ) :
    unitWave (1 : (ZMod Q)ˣ →* Circle) a n = unitWave (1 : (ZMod Q)ˣ →* Circle) b n := by
  let y := ZMod.unitOfCoprime a ha / ZMod.unitOfCoprime b hb
  have hy : (y:ZMod Q) * (b:ZMod Q) = a := by
    change (↑(y * ZMod.unitOfCoprime b hb):ZMod Q) = _
    rw [show y * ZMod.unitOfCoprime b hb = _ from div_mul_cancel _ _,
      ZMod.coe_unitOfCoprime]
  let f := fun u : (ZMod Q)ˣ => if (n:ZMod Q) = u.val * b then (1:ℂ) else 0
  have he := Equiv.sum_comp (Equiv.mulRight y) f
  simp only [show ∀ u, (Equiv.mulRight y) u = u*y from fun _ => rfl,f,Units.val_mul,mul_assoc,hy] at he
  simp only [unitWave,cmean,MonoidHom.one_apply,Circle.coe_one,he]

theorem TendsOne.units_equal (hd : TendsOne d) {a b : Fin Q}
    (ha : a.val.Coprime Q) (hb : b.val.Coprime Q) (t : ℝ) :
    Tendsto (fun i => classSum d Q a t i - classSum d Q b t i) d.P (𝓝 0) := by
  have : Finite ((ZMod Q)ˣ →* Circle) := finite_dual _
  let _ := Fintype.ofFinite ((ZMod Q)ˣ →* Circle)
  have hh (ξ : (ZMod Q)ˣ →* Circle) : Tendsto
      (fun i => twistSum d ξ a t i - twistSum d ξ b t i) d.P (𝓝 0) := by
    by_cases h : ξ = 1
    · subst ξ
      simp only [twistSum,principal_equal ha hb,sub_self]
      exact tendsto_const_nhds
    have ht := cancel_nontrivial (hd.dilate t).coherent h a.val
    have hu := cancel_nontrivial (hd.dilate t).coherent h b.val
    have hs := ht.sub hu
    rw [sub_zero] at hs
    exact hs
  have hs := tendsto_finsetSum univ fun ξ _ => hh ξ
  rw [sum_const_zero] at hs
  refine hs.congr' (Eventually.of_forall fun i => ?_)
  dsimp only
  rw [classSum_expansion a,classSum_expansion b,sum_sub_distrib]

end Pythagorean.Signal

