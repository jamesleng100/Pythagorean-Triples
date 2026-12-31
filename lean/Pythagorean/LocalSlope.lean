import Pythagorean.LocalWalk

/-!
# Identification of the local slope
-/

noncomputable section

namespace Pythagorean.Local

variable {d : ℕ} {δ : ℝ} {g : D → ℂ} {x : D}

theorem arch_zero (h : arch x = 0) : x = 1 := by
  have he := Real.exp_log (real_pos x)
  change Real.exp (arch x) = (x.val : ℝ) at he
  rw [h,Real.exp_zero] at he
  apply Subtype.ext
  change x.val = 1
  exact_mod_cast he.symm

theorem BoundedLog.subtract (h : BoundedLog d δ g) (γ : ℂ) :
    BoundedLog d δ (fun q => g q - γ * arch q) := by
  obtain ⟨C,hC⟩ := h.bound
  refine ⟨h.pos,?_,C+‖γ‖*δ,?_⟩
  · intro q hq r hr hh
    rw [h.add q hq r hr hh,arch_mul,Complex.ofReal_add]
    ring
  intro q hq
  apply (norm_sub_le _ _).trans
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact add_le_add (hC _ hq) (mul_le_mul_of_nonneg_left hq.2.le (norm_nonneg _))

theorem BoundedLog.linear (h : BoundedLog d δ g) :
    ∃ (γ : ℂ) (ε : ℝ), 0 < ε ∧ ε ≤ δ ∧ ∀ q ∈ cell d ε, g q = γ * arch q := by
  by_cases he : ∃ x ∈ cell d δ, 0 < arch x
  · obtain ⟨x,hx,hx'⟩ := he
    let γ : ℂ := g x / arch x
    have hz : g x - γ * arch x = 0 :=
      sub_eq_zero.mpr (div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hx'.ne')).symm
    exact ⟨γ,arch x,hx',((le_abs_self _).trans_lt hx.2).le,fun _ hq =>
      sub_eq_zero.mp ((h.subtract γ).zero hx hx' hz hq)⟩
  refine ⟨0,δ,h.pos,le_rfl,?_⟩
  intro q hq
  have h₁ : arch q ≤ 0 := le_of_not_gt fun hh => he ⟨q,hq,hh⟩
  have h₂ : arch q⁻¹ ≤ 0 := le_of_not_gt fun hh => he ⟨q⁻¹,cell_inv hq,hh⟩
  rw [arch_inv] at h₂
  rw [arch_zero (show arch q = 0 by linarith),h.one,zero_mul]

end Pythagorean.Local

