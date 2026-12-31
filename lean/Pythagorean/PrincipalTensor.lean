import Pythagorean.PrincipalFourier
import Pythagorean.PrincipalProduct

/-!
# Scalar Fourier estimates for a tuple are enough

The scalar tests here are completely multiplicative phases in the
application to linear forms.
-/

noncomputable section

namespace Pythagorean.Principal

open Finset Sieve
open scoped Classical

variable {I G X Y : Type} [Fintype I] [CommGroup G] [Fintype X] [Fintype Y]

def component (χ : (I → G) →* Circle) (i : I) := χ.comp (singleSlot i)

theorem tensor (χ : (I → G) →* Circle) (v : I → G) :
    (χ v : ℂ) = ∏ i, (component χ i (v i) : ℂ) := by
  have he : ∏ i, singleSlot i (v i) = v := by
    funext j
    rw [Finset.prod_apply,Finset.prod_eq_single j]
    · simp [singleSlot]
    · intro i _ hi
      simp [singleSlot,Ne.symm hi]
    simp
  have hh := congrArg (fun x => (χ x:ℂ)) he
  rw [map_prod] at hh
  exact hh.symm.trans (map_prod Circle.coeHom (fun i => χ (singleSlot i (v i))) univ)

theorem product_coefficient (p : I → X → G) (χ : (I → G) →* Circle) :
    coefficient (draws p) χ = ∏ i, coefficient (p i) (component χ i) := by
  unfold coefficient
  simp_rw [tensor χ]
  exact mean_factor (A := fun _ : I => X) (fun i x => (component χ i (p i x) : ℂ))

def ScalarNear (f : Y → I → G) (R : X → G) (ρ : ℝ) :=
  ∀ ψ : I → G →* Circle,
    ‖cmean (fun y => ∏ i, (ψ i (f y i) : ℂ)) - ∏ i, coefficient R (ψ i)‖ ≤ ρ

theorem scalar_near {f : Y → I → G} {R : X → G} {ρ : ℝ}
    (hr : 0 ≤ ρ) (h : ScalarNear f R ρ) (u : I → G) :
    Near (empirical (fun y => u * f y)) (product (fun i x => u i * R x)) ρ := by
  let p := fun _ : I => R
  have hc : Close f (draws p) ρ := by
    intro χ
    rw [product_coefficient]
    unfold coefficient
    simpa only [tensor χ,p,coefficient] using h (component χ)
  have ht := fourier_near hr hc
  intro A ha
  have hh : Cosetal {x | u*x ∈ A} := by
    intro x hx y hy z hz
    change u*(x/y*z) ∈ A
    rw [show u*(x/y*z) = (u*x)/(u*y)*(u*z) by rw [mul_div_mul_left_eq_div]; ac_rfl]
    exact ha _ hx _ hy _ hz
  exact ht _ hh

end Pythagorean.Principal

