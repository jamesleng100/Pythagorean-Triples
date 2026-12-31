import Pythagorean.DifferentialFrame

/-!
# The two conclusions of the differential induction
-/

noncomputable section

namespace Pythagorean.Faces.AxisSystem.Frame

variable {E : Type} [Field E] [IsAlgClosed E] {k : Subfield E} [IsAlgClosed k]
    {p C n : ℕ} [Fact p.Prime] [CharP E p] {d : AxisSystem k p C}
    {a b c : Axis} {S : Subfield E} {f t r : E → E}

variable (h : d.Frame S a b c f t r)
include h

theorem divisible (hn : 0 < n) (hp : p ∣ n) : Kills (d.P (n • a)) f := by
  have ht := h.progression n
  rw [(CharP.cast_eq_zero_iff E p n).mpr hp,zero_smul,sub_zero] at ht
  have he := ht.minus h.fb (h.independent.first_two.mul_left hn).add_left h.closed h.df
  rw [add_sub_cancel_right] at he
  exact he.kills

theorem unit (hn : 0 < n) (hp : ¬ p ∣ n) (hf : Kills (d.P (n • a)) f) :
    Kills (d.P a) f := by
  have hi := h.independent.first_two
  have hj := hi.mul_left hn
  have h₀ := h.ta.multiple hi.left hn
  have h₁ : d.Vanishes S (n • a) f := ⟨h₀.inside,hf⟩
  have h₂ := (h₁.join h.fb hj h.closed h.df).sub (h.progression n)
  rw [sub_sub_cancel] at h₂
  have h₃ := h₂.of_scale (mt (CharP.cast_eq_zero_iff E p n).mp hp)
  have h₄ := h₃.minus h₀ hj.add_right.symm h.closed h.dt
  rw [add_sub_cancel_left] at h₄
  have h₅ := h.ab.minus (h.fb.sub h₄) hi.add_left h.closed (h.df.sub h.dt)
  rw [add_sub_cancel_right] at h₅
  have h₆ := h₅.add h.ta
  rw [sub_add_cancel] at h₆
  exact h₆.kills

end Pythagorean.Faces.AxisSystem.Frame

