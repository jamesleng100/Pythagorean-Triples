import Pythagorean.DirectionKernel
import Pythagorean.LatticeDiagonals

/-!
# Differential incidence by annihilating derivations

The three derivations f, t, r act only on the first, second and third
field respectively. The diagonal normalizations say f-t and f-r vanish
on the two sum directions. Then f-jt vanishes on the direction ja+b.
No dimension formula for a space of differentials is needed.
-/

noncomputable section

namespace Pythagorean.Faces.AxisSystem

variable {E : Type} [Field E] [IsAlgClosed E] {k : Subfield E} [IsAlgClosed k]
    {p C : ℕ} [Fact p.Prime] [CharP E p] {d : AxisSystem k p C}
    {a b c : Axis} {S : Subfield E} {f t r : E → E}

structure Frame (d : AxisSystem k p C) (S : Subfield E) (a b c : Axis) (f t r : E → E) :
    Prop where
  independent : Lin3 a b c
  closed : sep S = S
  df : DifferentialOn S f
  dt : DifferentialOn S t
  dr : DifferentialOn S r
  fb : d.Vanishes S b f
  fc : d.Vanishes S c f
  ta : d.Vanishes S a t
  tc : d.Vanishes S c t
  ra : d.Vanishes S a r
  rb : d.Vanishes S b r
  ab : d.Vanishes S (a+b) (f-t)
  ac : d.Vanishes S (a+c) (f-r)

namespace Frame

variable (h : d.Frame S a b c f t r)
include h

theorem antidiagonal : d.Vanishes S (b-c) (t+r) := by
  have hi := h.independent
  have h₁ : d.Vanishes S (a+b) (f-(t+r)) := by
    rw [← sub_sub]
    exact h.ab.sub (h.ra.join h.rb hi.first_two h.closed h.dr)
  have h₂ : d.Vanishes S (a+c) (f-(t+r)) := by
    rw [add_comm t,← sub_sub]
    exact h.ac.sub (h.ta.join h.tc hi.first_last h.closed h.dt)
  have h₃ := h₁.minus h₂ hi.diagonals h.closed (h.df.sub (h.dt.sum h.dr))
  rw [add_sub_add_left_eq_sub] at h₃
  have h₄ := h.fb.minus h.fc hi.last_two h.closed h.df
  simpa only [sub_sub_cancel] using h₄.sub h₃

theorem induction_step (j : ℕ) (hj : d.Vanishes S (j • a + b) (f-(j:E) • t)) :
    d.Vanishes S ((j+1) • a + b) (f-((j+1:ℕ):E) • t) := by
  have hi := h.independent
  have hd : DifferentialOn S (f - (j:E) • t) := h.df.sub (h.dt.scale j)
  have h₁ := hj.minus (h.fc.sub (h.tc.scale j)) (hi.step j).last_two h.closed hd
  have h₂ := (h.ta.add h.ra).translate h.antidiagonal hi.diff h.closed (h.dt.sum h.dr) j
  rw [← add_sub_assoc] at h₂
  have h₃ : d.Vanishes S (j • a + b - c) (f-((j+1:ℕ):E) • t-r) := by
    have he : f-((j+1:ℕ):E) • t-r = (f-(j:E) • t)-(t+r) := by
      rw [Nat.cast_add,Nat.cast_one,add_smul,one_smul]
      abel
    rw [he]
    exact h₁.sub h₂
  have h₄ : d.Vanishes S (a+c) (f-((j+1:ℕ):E) • t-r) := by
    rw [sub_right_comm]
    exact h.ac.sub ((h.ta.join h.tc hi.first_last h.closed h.dt).scale _)
  have hd' : DifferentialOn S (f-((j+1:ℕ):E) • t-r) :=
    (h.df.sub (h.dt.scale _)).sub h.dr
  have hs := h₃.join h₄ (hi.step j).skew h.closed hd'
  rw [show j • a+b-c+(a+c) = (j+1) • a+b by rw [succ_nsmul]; abel] at hs
  simpa only [sub_add_cancel] using
    hs.add (h.ra.translate h.rb hi.first_two h.closed h.dr (j+1))

theorem progression (j : ℕ) : d.Vanishes S (j • a+b) (f-(j:E) • t) := by
  induction j with
  | zero => simpa using h.fb
  | succ j ih => exact h.induction_step j ih

end Frame

end Pythagorean.Faces.AxisSystem

