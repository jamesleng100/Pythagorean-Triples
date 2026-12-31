import Pythagorean.ModelFinite
import Pythagorean.CentralTransfer
import Pythagorean.Forbid

/-!
# Forbidding a nontrivial commutator in a simple image

On the scalar quotient the two lift parameters are equal exactly
when the quotient of their operators is a scalar. Its commutator
with every group element must then act trivially.
-/

noncomputable section

namespace Pythagorean.Labels

open Projective Recovery

variable {H Λ A K V ι : Type} [Group H] [CommGroup Λ] [AddCommGroup A]
  [Field K] [AddCommGroup V] [Module K V]
  {σ : H →* Λ} {R : H →* AddAut A} {ρ : H →* (V ≃ₗ[K] V)} {m : D → H}
  {u : ι → Weights} {P : Ultrafilter ι} {c : H} {x z t : V}

structure SimpleAction (σ : H →* Λ) (R : H →* AddAut A) (ρ : H →* (V ≃ₗ[K] V))
    (m : D → H) : Prop where
  kernel : CentralKernel σ R
  defect : CentralDefect R m
  generates : Generates m
  respects : Respects R ρ
  scalar : ∀ g, (∀ j, Commute (ρ g) (ρ j)) → Proportional (ρ g) 1

namespace SimpleAction

variable (h : SimpleAction σ R ρ m)

def model : Projective.Model K V where
  U q := ρ (m q)
  radical q hc := h.scalar _ (h.generates.commutes _ _ hc)
  bounded := by
    obtain ⟨e,he,h'⟩ := h.respects.powers h.kernel
    refine ⟨e,he,fun q => ?_⟩
    rw [← map_pow]
    exact h.scalar _ (h' _)
  mul q r := by
    have hs := h.scalar (errorValue m (q,r)) (fun j =>
      (h.respects.commutes (h.defect q r j)).symm)
    have hh := (Proportional.refl (ρ (m q * m r))).mul hs
    change Proportional (ρ (m q * m r) * ρ ((m q * m r)⁻¹ * m (q*r))) _ at hh
    rw [← map_mul,mul_inv_cancel_left,mul_one,map_mul ρ (m q)] at hh
    exact hh.symm

include h in
theorem forbid (hd : DiffuseQuotients u P) (hu : UniformQuotients u P)
    (hn : x ≠ 0 ∨ z ≠ 0 ∨ t ≠ 0)
    (hs : ¬ Rare u P {p | ρ (m (legOne p)) x + ρ (m (legTwo p)) z + t = 0})
    (hc : ρ c ≠ 1) : Forbid R m c := by
  let S := h.model
  have : Finite (D ⧸ S.J) := S.finite hd hu hn hs
  unfold Forbid
  apply FiniteTest.of_finite S.η
  intro q r he g hh
  have h₀ : Proportional (ρ (m q)) (ρ (m r)) := (S.equiv q r).mp he
  have h₁ : Proportional (ρ (m q * (m r)⁻¹)) 1 := by
    have h₂ := h₀.mul (Proportional.refl ((ρ (m r))⁻¹))
    rw [mul_inv_cancel] at h₂
    rw [map_mul,map_inv]
    exact h₂
  apply hc
  rw [← h.respects _ _ hh]
  unfold swapError
  rw [map_mul,map_inv,map_mul ρ g,map_mul ρ (m q * (m r)⁻¹),
    (h₁.commutes (ρ g)).eq,inv_mul_cancel]

end SimpleAction

end Pythagorean.Labels
