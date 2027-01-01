import Pythagorean.SignalWindow
import Pythagorean.ShapeWindow

/-!
# The real size of the first rational leg on a narrow grid

In logarithmic coordinates it differs from log(2B/A) by at most 3/e
once B ≥ 3e and the separation is at least e.
-/

noncomputable section

namespace Pythagorean.Joint

open Local Sieve

def target (A B : ℕ) : ℝ := arch (posNat 2) + arch (posNat B) - arch (posNat A)

theorem log_box {e A L t : ℕ} (he : 0 < e) (hA : 3*e ≤ A) (hL : 0 < L)
    (hl : A*L ≤ t) (hu : t ≤ (A+3)*L) :
    |arch (posNat t) - (arch (posNat A) + arch (posNat L))| ≤ 1/(e:ℝ) := by
  have ha : 0 < A := by omega
  have hb := mul_pos ha hL
  have ht := hb.trans_le hl
  rw [← arch_mul,← posNat_mul ha hL,abs_le]
  constructor
  · have hh := Signal.arch_upper hb ht he (Nat.mul_le_mul (Nat.le_succ _) hl)
    rw [arch_div] at hh
    linarith
  · rw [← arch_div]
    apply Signal.arch_upper ht hb he
    refine (Nat.mul_le_mul_left _ hu).trans ?_
    rw [← mul_assoc,← mul_assoc]
    exact Nat.mul_le_mul_right _ (by nlinarith)

theorem log_hypotenuse (a : Param) {e : ℕ} (he : 0 < e) (ha : e*a.n ≤ a.m) :
    |arch (posNat a.third) - (arch (posNat a.m) + arch (posNat a.m))| ≤ 1/(e:ℝ) := by
  have hm := a.hn.trans a.hnm
  have hb := mul_pos hm hm
  have hl : a.m*a.m ≤ a.third := by rw [← sq]; exact Nat.le_add_right _ _
  rw [← arch_mul,← posNat_mul hm hm,abs_le]
  constructor
  · have hh := Signal.arch_upper hb a.third_pos he (Nat.mul_le_mul (Nat.le_succ _) hl)
    rw [arch_div] at hh
    linarith
  rw [← arch_div]
  apply Signal.arch_upper a.third_pos hb he
  have hx := Nat.mul_le_mul ha a.hnm.le
  unfold Param.third
  nlinarith

theorem first_arch (g : Grid) {e N : ℕ} (he : 0 < e) (hb : 3*e ≤ g.B)
    (hs : e * (g.B+2) ≤ g.A+1) (x : Grid.Square N) :
    |arch (legOne (g.shape x)) - target g.A g.B| ≤ 3*(1/(e:ℝ)) := by
  let L := g.Q*(N+1)
  have hL : 0 < L := mul_pos g.pos (Nat.succ_pos _)
  have hm : g.A*L ≤ (g.shape x).m := by
    change g.A*(g.Q*(N+1)) ≤ g.m x
    rw [mul_left_comm]
    unfold Grid.m
    exact (Nat.mul_le_mul_left _ (by rw [Nat.add_mul,one_mul]; omega)).trans (Nat.le_succ _)
  have hm' : (g.shape x).m ≤ (g.A+3)*L := by
    refine (g.shape_bound x).trans ?_
    unfold L
    rw [← mul_assoc (g.A+3),mul_comm (g.A+3)]
    apply Nat.mul_le_mul_right
    unfold Grid.size
    rw [show g.A + 3 = g.A + 2 + 1 from rfl,Nat.mul_add g.Q (g.A+2) 1,mul_one]
    have := g.pos
    omega
  have hn : g.B*L ≤ (g.shape x).n := by
    change g.B*(g.Q*(N+1)) ≤ g.n x
    rw [mul_left_comm]
    unfold Grid.n
    exact (Nat.mul_le_mul_left _ (by omega)).trans (Nat.le_add_right _ _)
  have hn' : (g.shape x).n ≤ (g.B+3)*L := by
    have h₁ : g.B*(N+1)+x.2.val+1+1 ≤ (g.B+3)*(N+1) := by
      rw [Nat.add_mul]
      omega
    change g.n x ≤ (g.B+3)*(g.Q*(N+1))
    rw [mul_left_comm]
    refine le_trans ?_ (Nat.mul_le_mul_left _ h₁)
    rw [Nat.mul_add g.Q _ 1,mul_one]
    exact Nat.add_le_add_left g.small.le _
  have ha := abs_le.mp (log_box he (hb.trans g.ordered) hL hm hm')
  have hc := abs_le.mp (log_box he hb hL hn hn')
  have hd := abs_le.mp (log_hypotenuse (g.shape x) he (g.separation hs x))
  have hp := (g.shape x).hn
  have hq := hp.trans (g.shape x).hnm
  rw [legOne,arch_div,Param.first,posNat_mul (mul_pos (by decide : 0 < 2) hq) hp,
    posNat_mul (by decide : 0 < 2) hq,arch_mul,arch_mul,target,abs_le]
  constructor <;> linarith

end Pythagorean.Joint

