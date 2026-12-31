import Pythagorean.Triangles

/-!
# Rectangular grids inside ordinary parameter triangles

A fixed grid consists of a modulus, a residue for the second
coordinate and two integer offsets. Each side has N+1 choices,
so the probability law is defined even for N = 0.
-/

noncomputable section

namespace Pythagorean

structure Grid where
  Q : ℕ
  b : ℕ
  small : b < Q
  A : ℕ
  B : ℕ
  ordered : B ≤ A

namespace Grid

abbrev Square (N : ℕ) := Fin (N+1) × Fin (N+1)

variable (g : Grid) {N : ℕ}

def m (x : Square N) := g.Q * ((g.A+1)*(N+1) + x.1.val + 1) + 1
def n (x : Square N) := g.Q * (g.B*(N+1) + x.2.val + 1) + g.b

theorem pos : 0 < g.Q := lt_of_le_of_lt (Nat.zero_le _) g.small

theorem n_pos (x : Square N) : 0 < g.n x := by
  have h := g.pos
  unfold n
  positivity

theorem m_gt_n (x : Square N) : g.n x < g.m x := by
  have h := Nat.mul_le_mul_right (N+1) g.ordered
  have hh : g.B*(N+1)+x.2.val+1+1 ≤ (g.A+1)*(N+1)+x.1.val+1 := by
    rw [Nat.add_mul,one_mul]
    omega
  have ht := Nat.mul_le_mul_left g.Q hh
  rw [Nat.mul_add g.Q _ 1,Nat.mul_one] at ht
  unfold n m
  have hb := g.small
  omega

def shape (x : Square N) : Param := ⟨g.m x,g.n x,g.n_pos x,g.m_gt_n x⟩

theorem shape_injective (N) : Function.Injective (@shape g N) := by
  intro x y he
  have hm : g.m x = g.m y := congrArg Param.m he
  have hn : g.n x = g.n y := congrArg Param.n he
  have h₁ := Nat.eq_of_mul_eq_mul_left g.pos (Nat.add_right_cancel hm)
  have h₂ := Nat.eq_of_mul_eq_mul_left g.pos (Nat.add_right_cancel hn)
  exact Prod.ext (Fin.ext (Nat.add_left_cancel (Nat.add_right_cancel h₁)))
    (Fin.ext (Nat.add_left_cancel (Nat.add_right_cancel h₂)))

def size := g.Q * (g.A+2) + 1

theorem shape_bound (x : Square N) : (g.shape x).m ≤ g.size * (N+1) := by
  have hh : (g.A+1)*(N+1) + x.1.val + 1 ≤ (g.A+2)*(N+1) := by
    rw [show g.A+2 = g.A+1+1 from rfl,Nat.add_mul (g.A+1),one_mul]
    omega
  have ht := Nat.mul_le_mul_left g.Q hh
  change g.m x ≤ _
  unfold m size
  rw [Nat.add_mul (g.Q * (g.A+2)),one_mul,Nat.mul_assoc]
  omega

theorem first_residue (x : Square N) :
    (g.shape x).m ≡ 1 [MOD g.Q] := by
  change (g.m x) % g.Q = 1 % g.Q
  simp [m,Nat.add_mod]

theorem second_residue (x : Square N) :
    (g.shape x).n ≡ g.b [MOD g.Q] := by
  change (g.n x) % g.Q = g.b % g.Q
  simp [n,Nat.add_mod]

end Grid

end Pythagorean
