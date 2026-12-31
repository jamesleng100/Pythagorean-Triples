import Pythagorean.CubeCenteredDetection
import Pythagorean.CubePrime

/-!
# Transferring a residual correlation and keeping the constant axis phase
-/

noncomputable section

namespace Pythagorean.Cube

open Sieve Gaussian

variable {I : Type} {M N C : ℕ} [Fact M.Prime] {δ : ℝ}
    {a : Lattice} {s : Finset I} {v : I → Lattice}

def Axis.residual (u : Axis a) (s : Finset I) (v : I → Lattice) (N : ℕ)
    (χ : D →* Circle) (c : ℂ) (f : I → ℤ → ℂ) :=
  corr a s v N χ f - ((χ (posNat u.d):ℂ) * c) * corr a s v N 1 f

theorem Axis.center_lower (u : Axis a) (h : budget u.w s v * (N+1) < M)
    (hc : 0 < C) (hd : 0 < δ) (hM : M ≤ 2*C*(N+1)) {χ : D →* Circle} {c : ℂ}
    {f : I → ℤ → ℂ} (hh : δ * scale N ≤ ‖u.residual s v N χ c f‖) :
    let g : Plane M → ℂ := u.fence (M := M) N * liftForms M s v f
    δ / (2*(C:ℝ))^2 ≤
      ‖test (project M u.w) g (pad (u.extent N) M χ) -
        c * test (project M u.w) g (pad (u.extent N) M 1)‖ := by
  let G : Plane M → ℂ := fun x => u.fence N x * liftForms M s v f x
  let V := fun (ψ : D →* Circle) (x : Plane M) =>
    pad (u.extent N) M ψ (project M u.w x) * G x
  have he : u.residual s v N χ c f =
      (χ (posNat u.d):ℂ) * (∑ x, (V χ x - c * V 1 x)) := by
    rw [residual,u.transfer_eq h,u.transfer_eq h,Finset.sum_sub_distrib,← Finset.mul_sum,
      MonoidHom.one_apply,Circle.coe_one,one_mul]
    unfold V G
    ring
  change δ / (2*(C:ℝ))^2 ≤ ‖cmean (V χ) - c * cmean (V 1)‖
  rw [← mean_mul,← mean_sub]
  rw [he,norm_mul,Circle.norm_coe,one_mul] at hh
  exact plane_lower hc hd hM hh

end Pythagorean.Cube

