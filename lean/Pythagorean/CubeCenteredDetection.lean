import Pythagorean.CubeCentered

/-!
# A large centered correlation forces a centered interval sum
-/

noncomputable section

namespace Pythagorean.Cube

open Sieve Filter

theorem Structure.center_detect (h : Structure) (B d : ℕ) (h₀ : 0 < d)
    {δ : ℝ} (hd : 0 < δ) :
    ∃ (Q b : ℕ) (α : ℝ), 0 < Q ∧ 0 < b ∧ 0 < α ∧
    ∀ᶠ N : ℕ in atTop, ∀ (M : ℕ) [Fact M.Prime], N < M → M ≤ B*N →
      ∀ (X : Type) [AddCommGroup X] [Fintype X] (L : X →+ ZMod M) (w : ZMod M →+ X),
        (∀ t, L (w t) = t) → ∀ g, Factors L d g → ∀ χ : D →* Circle, ∀ c : ℂ, ‖c‖ ≤ 1 →
        δ ≤ ‖test L g (pad N M χ) - c * test L g (pad N M 1)‖ →
        ∃ r, α * M ≤ ‖∑ n ∈ chunk N Q b r, center χ c n‖ := by
  obtain ⟨Q,R,hQ,hR,hN⟩ := h B d h₀ (δ/2/4) (by positivity)
  obtain ⟨b,α,hb,ha,hα⟩ := kernel_choices Q hR (half_pos hd)
  refine ⟨Q,b,α,hQ,hb,ha,?_⟩
  filter_upwards [hN] with N hn
  intro M _ hM hm X _ _ L w hw g hg χ c hc hl
  obtain ⟨K,hK,ht⟩ := hn M hM hm
  by_contra! hs
  have hh := hK.smooth_bound hQ hR.le hb hM (center χ c) (center_bound hc χ)
    (α := α) (fun r => (hs r).le)
  have hu (x : ZMod M) :
      ‖smooth N K (phaseAt χ) x - c*smooth N K (phaseAt 1) x‖ ≤
      2 * (Fintype.card (Cells Q b) * R * α + R/b) := by
    rw [smooth_center,norm_mul,show ‖(2:ℂ)‖ = 2 by norm_num]
    exact mul_le_mul_of_nonneg_left (hh x) (by norm_num)
  have hv := hl.trans (pair_control hw hg (by positivity : 0 < δ/2/4) (ht χ) (ht 1) hc hu)
  linarith only [hv,hα]

end Pythagorean.Cube

