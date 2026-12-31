import Pythagorean.PrincipalCharacter

/-!
# From one-dimensional detection to the coset atom estimate
-/

noncomputable section

namespace Pythagorean.Principal

open Gaussian Filter

theorem coset_atoms (h : LineDetection) : CosetAtoms := by
  intro L hl δ hd
  obtain ⟨d,ρ,hr,hcut⟩ := h L hl (δ/2) (half_pos hd)
  let α := ρ^2 * (δ/2) / (4*d+1)
  have ha : 0 < α := by unfold α; positivity
  refine ⟨α,ha,?_⟩
  filter_upwards [eventually_ge_atTop 1,hcut] with N hn ht
  intro C hc hp i H hi
  obtain ⟨t,hsub,hdect⟩ := ht i
  have hn' : 0 < N := hn
  have hne : C.Nonempty := by
    by_contra he
    rw [Set.not_nonempty_iff_eq_empty.mp he] at hp
    simp [portion,Concentration.flag] at hp
    exact hd.not_ge hp
  obtain ⟨u,hu⟩ := hne
  by_contra! hsmall
  let π := QuotientGroup.mk' (differences hc hu)
  let g := fun n => π (singleSlot i (posNat n))
  have hg (n m : ℕ) (he : g n = g m) : Same H (posNat m) (posNat n) :=
    slot_unique hc hu hi _ _ he.symm
  have h₁ := detect_coset hc hu hd hr hp hdect
  have h₂ := collision_bound hn' ha.le g hg hsub hsmall
  have he : α * (4*d+1) = ρ^2 * (δ/2) := div_mul_cancel₀ _ (by positivity)
  have hs : 4*d*α < ρ^2 * (δ/2) := by linarith only [ha,he]
  have hm : 0 < (↑(2*N:ℕ) : ℝ)^2 := by positivity
  apply (mul_lt_mul_of_pos_right hs hm).not_ge
  calc
    _ = (ρ * (↑(2*N:ℕ) : ℝ))^2 * (δ/2) := by ring
    _ ≤ 4 * collisions t g := h₁
    _ ≤ _ := (mul_le_mul_of_nonneg_left h₂ (by norm_num : (0:ℝ) ≤ 4)).trans_eq (by ring)

end Pythagorean.Principal

