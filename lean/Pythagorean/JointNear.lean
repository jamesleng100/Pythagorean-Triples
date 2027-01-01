import Pythagorean.JointCongruence
import Pythagorean.JointResample
import Pythagorean.JointArch
import Pythagorean.LocalContinuity

/-!
# A common estimate for resampling and for multiplication by a prime
-/

noncomputable section

namespace Pythagorean.Joint

open Sieve Local Successive Filter Spectrum

theorem pos_one : posNat 1 = 1 := by apply Subtype.ext; simp

variable {d e p : ℕ}

theorem pos_modulus {a : ℕ} (ha : 0 < a) (h : a ≡ 1 [MOD d]) :
    posNat a ∈ Local.modulus d :=
  ⟨a,1,ha,by decide,Nat.coprime_one_left _,h,by rw [pos_one,div_one]⟩

theorem leg_residue (i : Five) (hd : 0 < d) (hr : d ≤ (pool i).R) (x : Sample i) :
    legOne (shape i x) / (posNat 2 * posNat (shape i x).n) ∈ Local.modulus d := by
  let a := shape i x
  have hh : a.m ≡ 1 [MOD d] ∧ a.n ≡ 0 [MOD d] :=
    (pool i).fixed_residues hd hr x.1.2 (ordered i.1 x.1.1) x.2
  have h₃ : a.third ≡ 1 [MOD d] := by
    simpa [Param.third] using (hh.1.pow 2).add (hh.2.pow 2)
  have hm := a.hn.trans a.hnm
  have he : legOne a / (posNat 2 * posNat a.n) = posNat a.m / posNat a.third := by
    rw [legOne,Param.first,posNat_mul (mul_pos (by decide : 0 < 2) hm) a.hn,
      posNat_mul (by decide : 0 < 2) hm]
    rw [div_right_comm,show posNat 2 * posNat a.m * posNat a.n =
      posNat a.m * (posNat 2 * posNat a.n) by ac_rfl,mul_div_cancel_right]
  rw [show shape i x = a from rfl,he]
  exact (Local.modulus d).div_mem (pos_modulus hm hh.1) (pos_modulus a.third_pos h₃)

theorem leg_arch (i : Five) (he : 0 < e) (hl : 3*e ≤ i.1) (x : Sample i) :
    |arch (legOne (shape i x)) - target (offset i.1 x.1.1) (i.1+1)| ≤ 3*(1/(e:ℝ)) := by
  refine first_arch ((pool i).grid x.1.2 _ _ (ordered i.1 x.1.1)) he
    (hl.trans (Nat.le_succ _)) ?_ x.2
  change e * (i.1+1+2) ≤ offset i.1 x.1.1 + 1
  have hh := Nat.mul_le_mul_right (i.1+1+2) (show e ≤ i.1+1 by omega)
  nlinarith [far i.1 x.1.1,show 0 ≤ i.1^3 from Nat.zero_le _]

theorem first_shift (i : Five) (hd : 0 < d) (hr : d ≤ (pool i).R)
    (hy : d^(2*(pool i).R+1) ≤ (pool i).Y) (he : 0 < e) (hl : 3*e ≤ i.1)
    (hp : 0 < p) (x y : Sample i)
    (hA : p * offset i.1 y.1.1 = offset i.1 x.1.1)
    (hn : ∀ q : AtPrime (pool i).Y, q.val ≤ (pool i).R →
      p * (pool i).residue x.1.2 q ≡ (pool i).residue y.1.2 q [MOD power q]) :
    let z := posNat p * legOne (shape i x) / legOne (shape i y)
    z ∈ Local.modulus d ∧ |arch z| ≤ 6*(1/(e:ℝ)) := by
  constructor
  · have ht : posNat (p * (shape i x).n) / posNat (shape i y).n ∈ Local.modulus d :=
      (pool i).n_modulus hd hr hy y.1.2 (ordered i.1 y.1.1) y.2
        (mul_pos hp (shape i x).hn) (fun q hq =>
          (((pool i).realized_n x.1.2 (ordered i.1 x.1.1) x.2 q).mul_left p).trans (hn q hq))
    rw [posNat_mul hp (shape i x).hn] at ht
    have hh := (Local.modulus d).mul_mem ht ((Local.modulus d).div_mem
      (leg_residue i hd hr x) (leg_residue i hd hr y))
    rw [div_div_div_comm (legOne _),mul_div_mul_left_eq_div,mul_div_assoc (posNat p),
      mul_assoc (posNat p),mul_comm (posNat _ / posNat _) (_ / _),div_mul_cancel,
      ← mul_div_assoc (posNat p)] at hh
    exact hh
  · have hx := abs_le.mp (leg_arch i he hl x)
    have hy' := abs_le.mp (leg_arch i he hl y)
    have h₀ : 0 < offset i.1 y.1.1 := lt_of_lt_of_le (by positivity) (far _ _)
    rw [target,← hA,posNat_mul hp h₀,arch_mul] at hx
    rw [target] at hy'
    rw [arch_div,arch_mul,abs_le]
    constructor <;> linarith

end Pythagorean.Joint

