import Pythagorean.CubeStructure

/-!
# A fixed finite list detects a large correlation in any transverse system
-/

noncomputable section

namespace Pythagorean.Cube

open Sieve Filter

theorem Structure.detect (h : Structure) (B d : ℕ) (h₀ : 0 < d) {δ : ℝ} (hd : 0 < δ) :
    ∃ (Q b : ℕ) (α : ℝ), 0 < Q ∧ 0 < b ∧ 0 < α ∧
    ∀ᶠ N : ℕ in atTop, ∀ (M : ℕ) [Fact M.Prime], N < M → M ≤ B*N →
      ∀ (X : Type) [AddCommGroup X] [Fintype X] (L : X →+ ZMod M) (w : ZMod M →+ X),
        (∀ t, L (w t) = t) → ∀ g, Factors L d g → ∀ χ : D →* Circle,
        δ ≤ ‖cmean (fun x => pad N M χ (L x) * g x)‖ →
        ∃ r, α * M ≤ ‖∑ n ∈ chunk N Q b r, phaseAt χ n‖ := by
  obtain ⟨Q,R,hQ,hR,hN⟩ := h B d h₀ (δ/4) (by positivity)
  obtain ⟨b,α,hb,ha,hα⟩ := kernel_choices Q hR hd
  refine ⟨Q,b,α,hQ,hb,ha,?_⟩
  filter_upwards [hN] with N hn
  intro M _ hM hm X _ _ L w hw g hg χ hl
  obtain ⟨K,hK,ht⟩ := hn M hM hm
  by_contra! hs
  have hp (n : ℕ) : ‖phaseAt χ n‖ ≤ 1 := (Circle.norm_coe _).le
  have hh := hK.smooth_bound hQ hR.le hb hM (phaseAt χ) hp
    (α := α) (fun r => (hs r).le)
  exact hα.not_ge (hl.trans (mean_compare hw hg (by positivity : 0 < δ/4) (ht χ) hh))

end Pythagorean.Cube

