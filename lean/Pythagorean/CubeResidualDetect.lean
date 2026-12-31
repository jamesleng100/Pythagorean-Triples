import Pythagorean.CubeResidual

/-!
# The centered detection lemma on the integer lattice

The other factors may vary freely with the scale. No bound on
the size of their common period is needed.
-/

noncomputable section

namespace Pythagorean.Cube

open Gaussian Sieve Filter

theorem Structure.residual_detect (h : Structure) {a : Lattice} (u : Axis a)
    {I : Type} (s : Finset I) (v : I → Lattice) (ht : ∀ i ∈ s, det a (v i) ≠ 0)
    {δ : ℝ} (hd : 0 < δ) :
    ∃ (Q b : ℕ) (α : ℝ), 0 < Q ∧ 0 < b ∧ 0 < α ∧
      ∀ᶠ N : ℕ in atTop, ∀ (χ : D →* Circle) (c : ℂ) (f : I → ℤ → ℂ), ‖c‖ ≤ 1 →
        (∀ i ∈ s, ∀ t, ‖f i t‖ ≤ 1) → δ * scale N ≤ ‖u.residual s v N χ c f‖ →
        ∃ r, α * (↑(2*N:ℕ) : ℝ) ≤
          ‖∑ n ∈ chunk (u.extent N) Q b r, center χ c n‖ := by
  let C := budget u.w s v
  have hc : 0 < C := lt_of_lt_of_le (by positivity : 0 < 5 + 2*size u.w)
    (budget_base u.w s v)
  obtain ⟨Q,b,α,hQ,hb,hα,he⟩ := h.center_detect (4*C*u.d) (2+s.card)
    (by omega) (by positivity : 0 < δ / (2*(C:ℝ))^2)
  refine ⟨Q,b,α,hQ,hb,hα,?_⟩
  filter_upwards [u.tendsto_extent.eventually he,
    u.tendsto_extent.eventually (eventually_gt_atTop 0)] with N hN hn
  intro χ c f hsmall hf hh
  obtain ⟨M,hM,h₁,h₂,h₃⟩ := u.prime_range hn hc
  letI : Fact M.Prime := ⟨hM⟩
  obtain ⟨hw,_,hm⟩ := budget_bounds h₁
  obtain ⟨w,hw'⟩ := u.right_inverse hw
  have hl := lift_factors h₁ (fun i hi => u.det_ne (ht i hi)) hf
  have hfg := (u.fence_factors hw N).mul hl
  have hu := (u.extent_bounds N).2
  obtain ⟨r,hr⟩ := hN M (by omega) h₃ (Plane M) (project M u.w) w hw' _ hfg χ c hsmall
    (u.center_lower h₁ hc hd h₂ hh)
  exact ⟨r,le_trans (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (by omega : 2*N ≤ M)) hα.le) hr⟩

end Pythagorean.Cube


