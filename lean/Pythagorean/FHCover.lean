import Pythagorean.FHEnergy

/-!
# Uniform control of the large spectra in Frantzikinakis–Host, §3.3
-/

noncomputable section

namespace Pythagorean.Cube.FH

open Filter Finset Sieve Concentration
open scoped Topology ComplexConjugate

open Fejer

variable {M : ℕ} [Fact M.Prime]

namespace Plan

/-- Condition (3.4), on one function. The half-width is Q V, before enlargement. -/
def Covers (P : Plan) (θ : ℝ) (u : ZMod M → ℂ) : Prop :=
  ∀ a, θ^2 ≤ ‖Fejer.fourier u a‖ → Fejer.length ((P.Q:ZMod M)*a) ≤ P.W

theorem covers_of_two (P : Plan) (hm : P.Fits M) {θ : ℝ} (ht : 0 < θ)
    (u : ZMod M → ℂ) (h : moment 1 (u - conv (P.K M) u) ≤ (θ^2/2)^4) :
    P.Covers θ u := by
  intro a ha
  suffices hn : Fejer.fourier (P.K M) a ≠ 0 from (support (P.nz hm) hm a hn).le
  intro hz
  let v := u - conv (P.K M) u
  have hb : (‖Fejer.fourier v a‖^2)^2 ≤ moment 1 v := by
    rw [← fourth]
    exact single_le_sum (fun i _ => sq_nonneg (‖Fejer.fourier v i‖^2)) (mem_univ a)
  have hs := hb.trans h
  rw [show Fejer.fourier v a = Fejer.fourier u a by
    unfold v
    rw [fourier_sub, conv_fourier, hz, zero_mul,sub_zero],
    ← pow_mul] at hs
  exact hs.not_gt (pow_lt_pow_left₀ ((half_lt_self (sq_pos_of_pos ht)).trans_le ha)
    (by positivity) (by decide))

end Plan

/-- A common factorial denominator and width exist without the inverse theorem,
even when all prefixes of every large prime cycle are considered together. -/
theorem factorial_cover {θ : ℝ} (ht : 0 < θ) :
    ∃ r : ℕ, ∃ hr : 0 < r,
      let P : Plan := ⟨r.factorial,r,Nat.factorial_pos _,hr⟩
      ∀ M : ℕ, ∀ [Fact M.Prime], P.Fits M → ∀ N : ℕ, N ≤ M →
        ∀ f : ℕ → ℂ, Multiplicative f → P.Covers θ (cut N M f) := by
  obtain ⟨r,hr,h⟩ := threshold_two (half_pos (sq_pos_of_pos ht))
  let P : Plan := ⟨r.factorial,r,Nat.factorial_pos _,hr⟩
  refine ⟨r,hr,?_⟩
  dsimp only
  intro M hM hm N hn f hf
  apply P.covers_of_two hm ht
  rw [conv_cut hn]
  exact h P.Q P.W M (dvd_refl _) P.period (le_of_eq (mul_comm _ _)) hm N hn f hf

end Pythagorean.Cube.FH
