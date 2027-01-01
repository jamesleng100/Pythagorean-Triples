import Pythagorean.FHEnlarge
import Pythagorean.FHUpgrade

/-!
# Higher-order structure with any spectral cover as in (3.4)
-/

noncomputable section

namespace Pythagorean.Cube.FH

open Filter Finset Sieve Concentration
open scoped Topology ComplexConjugate

/-- Theorem 3.3, uniformity estimate with the prescribed smoothing (3.8). -/
theorem tuned_two {θ : ℝ} (ht : 0 < θ) (hl : θ ≤ 1) (P : Plan)
    {M : ℕ} [Fact M.Prime] (hm : (P.enlarge ht).Fits M)
    {N : ℕ} (hn : N ≤ M) {f : ℕ → ℂ} (hf : Multiplicative f)
    (hc : P.Covers θ (cut N M f)) :
    gowers 2 (cut N M f - smooth N ((P.enlarge ht).K M) f) ≤ θ := by
  rw [← conv_cut hn]
  exact (gowers_le_iff _ _ ht.le).mpr (Plan.two_enlarge (cut_bound hf.disk) ht hl hm hc)

/-- The higher-order estimate is uniform over the choices of Q and V,
provided that the large spectrum is covered and the enlarged kernel fits. -/
theorem tuned (hi : Scale.Inverse) {s : ℕ} (hs : 2 ≤ s) {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ L : ℕ, ∀ θ : ℝ, ∀ ht : 0 < θ, θ ≤ δ → ∀ P : Plan,
      ∀ M : ℕ, ∀ [Fact M.Prime], L ≤ M → (P.enlarge ht).Fits M →
        ∀ N : ℕ, N ≤ M → ∀ f : ℕ → ℂ, Multiplicative f → P.Covers θ (cut N M f) →
          gowers s (cut N M f - smooth N ((P.enlarge ht).K M) f) ≤ ε := by
  obtain ⟨δM,δ,hδ,h⟩ := upgrade hi (s-1) he
  refine ⟨min 1 δ,lt_min one_pos hδ,δM,?_⟩
  intro θ ht hl P M hM hn hm N hN f hf hc
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hl
  have hu := (gowers_le_iff _ _ ht.le).mp (tuned_two ht h₁ P hm hN hf hc)
  have hd := h M hn N hN f hf ((P.enlarge ht).K M)
    (Fejer.unit_norm ((P.enlarge ht).nz hm) hm (P.enlarge ht).pos)
    (hu.trans (pow_le_pow_left₀ ht.le h₂ 4))
  rw [Nat.sub_add_cancel (by omega : 1 ≤ s)] at hd
  exact (gowers_le_iff _ _ he.le).mpr hd

end Pythagorean.Cube.FH
