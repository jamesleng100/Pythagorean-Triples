import Pythagorean.SignalTranslation

/-!
# Exact constancy from short approximate periods
-/

noncomputable section

namespace Pythagorean.Signal.Stable

variable {f : ℝ → ℂ} (h : Stable f)

include h

theorem close {u w : ℝ} (hw : u ≤ w) {ε : ℝ} (he : 0 < ε) :
    ‖f w - f u‖ ≤ ε := by
  obtain ⟨δ,hδ,hg⟩ := h.translate u w (by positivity : 0 < ε/16)
  let τ := (ε/2)*δ/(w-u+δ)
  have ht : 0 < w-u+δ := add_pos_of_nonneg_of_pos (sub_nonneg.mpr hw) hδ
  obtain ⟨a,ha,ha',hr⟩ := hg τ (by unfold τ; positivity)
  have h₀ := hδ.trans_le ha
  let n := ⌊(w-u)/a⌋₊
  have hn : (n:ℝ)*a ≤ w-u :=
    (le_div_iff₀ h₀).mp (Nat.floor_le (div_nonneg (sub_nonneg.mpr hw) h₀.le))
  have hn' : w-u < ((n:ℝ)+1)*a := (div_lt_iff₀ h₀).mp (Nat.lt_floor_add_one _)
  have hz := iterate h₀ hr n (by linarith)
  have hh : (n:ℝ)*τ ≤ ε/2 := by
    have hd : (n:ℝ)*δ ≤ w-u+δ := by
      linarith [mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg (α := ℝ) n)]
    unfold τ
    rw [← mul_div_assoc,div_le_iff₀ ht]
    linarith [mul_le_mul_of_nonneg_left hd (half_pos he).le]
  have hv := h.distance w (u+n*a)
  rw [abs_of_nonneg (show 0 ≤ w-(u+n*a) by linarith)] at hv
  exact (norm_sub_le_norm_sub_add_norm_sub _ (f (u+n*a)) _).trans
    ((add_le_add hv hz).trans (by linarith))

theorem constant (u w : ℝ) : f w = f u := by
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  by_contra hh
  have hp := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hh)
  have he := half_pos hp
  rcases le_total u w with hu|hu
  · exact (half_lt_self hp).not_ge (h.close hu he)
  have ht := h.close hu he
  rw [norm_sub_rev (f u)] at ht
  exact (half_lt_self hp).not_ge ht

end Pythagorean.Signal.Stable

