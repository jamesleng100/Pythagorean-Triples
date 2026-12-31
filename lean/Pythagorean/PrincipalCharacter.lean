import Pythagorean.PrincipalCuts

/-!
# Orthogonality transfers detection to a single coset
-/

noncomputable section

namespace Pythagorean.Principal

open Gaussian DiscreteDual PrimeScale Concentration Finset
open scoped Classical

variable {G : Type} [CommGroup G] {C : Set (Eight → D)} {u : Eight → D}
    {L : Eight → Lattice} {N d : ℕ} {i : Eight} {t : Fin d → Finset ℕ} {δ ρ : ℝ}

theorem quotient_norm (π : (Eight → D) →* G) (u : Eight → D) (L : Eight → Lattice)
    (N : ℕ) (ω : Ω G) :
    ‖wave (sample L N) (fun z => π (inputs L z) / π u) ω‖ =
      ‖∑ z ∈ sample L N, ((phase ω).comp π (inputs L z) : ℂ)‖ := by
  have hv (a b : G) : value (a/b) ω = (phase ω a : ℂ) * (phase ω (b⁻¹) : ℂ) := by
    rw [value,div_eq_mul_inv,map_mul,Circle.coe_mul]
  simp only [wave,hv,← sum_mul,MonoidHom.comp_apply]
  rw [norm_mul,Circle.norm_coe,mul_one]

theorem detect_coset (hc : Cosetal C) (hu : u ∈ C) (hd : 0 < δ) (hr : 0 < ρ)
    (hp : δ ≤ portion L N C) (ht : Detects L N i t (δ/2) ρ) :
    let π := QuotientGroup.mk' (differences hc hu)
    (ρ * (↑(2*N:ℕ) : ℝ))^2 * (δ/2) ≤
      4 * collisions t (fun n => π (singleSlot i (posNat n))) := by
  let π := QuotientGroup.mk' (differences hc hu)
  let f := fun z => π (inputs L z) / π u
  have he : δ * scale N ≤ ∑ z ∈ sample L N, flag (f z = 1) := by
    refine (mul_le_mul_of_nonneg_right hp (scale_pos _).le).trans_eq ?_
    rw [region_count]
    simp only [f,π,div_eq_one,quotient_test]
  refine wave_detect (scale_pos N) hd (by positivity) (region_card L N) he ?_
  intro ω hω
  rw [show ‖wave (sample L N) f ω‖ = _ from quotient_norm π u L N ω] at hω
  exact ht ((phase ω).comp π) hω

end Pythagorean.Principal

