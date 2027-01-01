import Pythagorean.JointLiftPrime

/-!
# The two endpoint probabilities for a prime dilation
-/

noncomputable section

namespace Pythagorean.Joint

open Sieve Successive Concentration

structure Move (i : Five) (p : ℕ) : Prop where
  prime : p.Prime
  angle : p ≤ i.1
  block : p ≤ (pool i).R

namespace Move

variable {i : Five} {p : ℕ} (h : Move i p)

abbrev u : AtPrime i.1 := place h.prime h.angle
abbrev v : AtPrime (pool i).Y :=
  place h.prime (h.block.trans ((pool i).mid.trans (pool i).high).le)

def perm : Equiv.Perm (Sample i) :=
  ((tilt h.u).prodCongr ((pool i).raiseBy h.v)).prodCongr (Equiv.refl _)

def loss (x : Sample i) : ℝ :=
  flag (x.1.1 h.u = 0) + flag ((pool i).wraps h.v x.1.2)

def Good (x : Sample i) : Prop :=
  x.1.1 h.u ≠ 0 ∧ ¬(pool i).wraps h.v x.1.2

theorem good_angle {x : Sample i} (hx : h.Good x) :
    p * offset i.1 (h.perm x).1.1 = offset i.1 x.1.1 :=
  angle_step h.u x.1.1 hx.1

theorem good_residues {x : Sample i} (hx : h.Good x) (q : AtPrime (pool i).Y)
    (hq : q.val ≤ (pool i).R) :
    p * (pool i).residue x.1.2 q ≡ (pool i).residue (h.perm x).1.2 q [MOD power q] :=
  (pool i).raise_residue h.v x.1.2 hx.2 q hq

theorem good_low {x : Sample i} (hx : h.Good x) (δ : D →* Circle) :
    (pool i).lowProduct (h.perm x).1.2 δ =
      δ (posNat p) * (pool i).lowProduct x.1.2 δ :=
  (pool i).raise_low h.v x.1.2 h.block hx.2 δ

theorem loss_nonneg (x : Sample i) : 0 ≤ h.loss x :=
  add_nonneg (flag_bounds _).1 (flag_bounds _).1

theorem lost {x : Sample i} (hx : ¬h.Good x) : 1 ≤ h.loss x := by
  unfold Good at hx
  unfold loss
  by_cases ha : x.1.1 h.u = 0
  · rw [show flag (x.1.1 h.u = 0) = 1 from if_pos ha]
    exact le_add_of_nonneg_right (flag_bounds _).1
  have hb : (pool i).wraps h.v x.1.2 := Classical.byContradiction fun hb => hx ⟨ha,hb⟩
  rw [show flag ((pool i).wraps h.v x.1.2) = 1 from if_pos hb]
  exact le_add_of_nonneg_left (flag_bounds _).1

theorem angle_mean :
    avg (fun j : Angle i.1 => flag (j h.u = 0)) = 1 / ((i.1:ℝ)+1) := by
  rw [marginal (X := fun _ : AtPrime i.1 => Fin (i.1+1)) h.u (fun a => flag (a = 0)),
    boundary_probability,Fintype.card_fin,Nat.cast_add,Nat.cast_one]

theorem block_mean :
    avg (fun z : (pool i).Draw => flag ((pool i).wraps h.v z)) = 1 / ((pool i).R:ℝ) := by
  let s := pool i
  let a : Fin (s.width h.v) := (finRotate (s.width h.v)).symm 0
  change avg (fun z : s.Draw => flag ((z h.v).1 = a)) = 1 / (s.R:ℝ)
  rw [marginal (X := s.LocalDraw) h.v (fun b => flag (b.1 = a)),avg_prod]
  simp only [avg_const,boundary_probability,Fintype.card_fin]
  rw [Scales.width,if_pos (show h.v.val ≤ (pool i).R from h.block)]

theorem loss_mean : avg h.loss = 1 / ((i.1:ℝ)+1) + 1 / ((pool i).R:ℝ) := by
  rw [avg_prod]
  simp only [loss,avg_const]
  rw [avg_prod]
  simp only [avg_add,avg_const,h.angle_mean,h.block_mean]

end Move

end Pythagorean.Joint

