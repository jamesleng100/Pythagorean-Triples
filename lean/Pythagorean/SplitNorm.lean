import Pythagorean.JointResidue

/-!
# The difference and sum of two squares on a residue grid
-/

noncomputable section

namespace Pythagorean.Concentration

inductive Form
  | split
  | norm

namespace Form

variable {N p q : ℕ} (f : Form)

def value : Param → ℕ := match f with
  | .split => Param.second
  | .norm => Param.third

def sign {R : Type} [Ring R] : R := match f with
  | .split => 1
  | .norm => -1

def zero {d : ℕ} (t : Pair d) : Prop := t.1 ^ 2 = f.sign * t.2 ^ 2

theorem value_pos (a : Param) : 0 < f.value a := by
  cases f
  · exact a.second_pos
  · exact a.third_pos

theorem zero_iff (g : Grid) (d : ℕ) (x : Grid.Square N) :
    f.zero (reduction g d x) ↔ d ∣ f.value (g.shape x) := by
  rw [← ZMod.natCast_eq_zero_iff]
  change ((g.m x : ZMod d)^2 = f.sign * (g.n x : ZMod d)^2) ↔ _
  cases f
  · have h : g.n x ^ 2 ≤ g.m x ^ 2 := (g.shape x).sq_lt.le
    simp only [sign,value,Grid.shape,Param.second,one_mul,Nat.cast_sub h,Nat.cast_pow,
      sub_eq_zero]
  · simp only [sign,value,Grid.shape,Param.third,Nat.cast_add,Nat.cast_pow,neg_one_mul,
      eq_neg_iff_add_eq_zero]

def indicator (g : Grid) (p : ℕ) (x : Grid.Square N) := flag (p ∣ f.value (g.shape x))

def density (p : ℕ) [NeZero p] := avg (fun t : Pair p => flag (f.zero t))

theorem density_bounds (p : ℕ) [NeZero p] : 0 ≤ f.density p ∧ f.density p ≤ 1 :=
  ⟨avg_nonneg fun _ => (flag_bounds _).1,avg_le fun _ => (flag_bounds _).2⟩

theorem pair_law [NeZero p] (g : Grid) (hp : p.Coprime g.Q) (hd : p ≤ N+1) :
    |avg (fun x : Grid.Square N => f.indicator g p x) - f.density p| ≤ 3 * (p:ℝ) / (N+1) := by
  simpa only [indicator,density,f.zero_iff] using residue_estimate g hp hd f.zero

theorem joint_law [NeZero p] [NeZero q] (g : Grid) (h : p.Coprime q)
    (hc : (p*q).Coprime g.Q) (hd : p*q ≤ N+1) :
    |avg (fun x : Grid.Square N => f.indicator g p x * f.indicator g q x) -
      f.density p * f.density q| ≤ 3 * (↑(p*q) : ℝ) / (N+1) := by
  simpa only [indicator,density,f.zero_iff] using joint_estimate g h hc hd f.zero f.zero

theorem zero_implies_square {d : ℕ} {x y : Pair d} (hx : f.zero x) (hy : f.zero y) :
    (x.1*y.2)^2 = (y.1*x.2)^2 := by
  unfold zero at hx hy
  rw [mul_pow,mul_pow,hx,hy]
  ring

end Form

end Pythagorean.Concentration
