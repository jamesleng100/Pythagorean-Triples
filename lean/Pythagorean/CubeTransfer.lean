import Pythagorean.CubeLift
import Pythagorean.BoxEnergy

/-!
# Exact transfer, including the loss in normalization
-/

noncomputable section

namespace Pythagorean.Cube

open Gaussian Sieve Finset

variable {I : Type} {M N : ℕ} [Fact M.Prime]
    {s : Finset I} {a : Lattice} {v : I → Lattice}

def corr (a : Lattice) (s : Finset I) (v : I → Lattice) (N : ℕ)
    (χ : D →* Circle) (f : I → ℤ → ℂ) :=
  ∑ z ∈ Gaussian.box N, clip (2*N) χ (dot a z) * ∏ i ∈ s, f i (dot (v i) z)

theorem Axis.transfer_eq (u : Axis a) (h : budget u.w s v * (N+1) < M)
    (χ : D →* Circle) (f : I → ℤ → ℂ) :
    corr a s v N χ f = (χ (posNat u.d):ℂ) *
    ∑ x : Plane M, pad (u.extent N) M χ (project M u.w x) *
      (u.fence N x * liftForms M s v f x) := by
  obtain ⟨_,hw,hn⟩ := budget_bounds h
  let G : Plane M → ℂ := fun x =>
    pad (u.extent N) M χ (project M u.w x) * (u.fence N x * liftForms M s v f x)
  have hs (x : Plane M) (hx : back x ∉ Gaussian.box N) : G x = 0 := by
    dsimp only [G]
    by_contra hh
    exact hx (u.fence_support hn χ x
      (left_ne_zero_of_mul (right_ne_zero_of_mul hh)) (left_ne_zero_of_mul hh))
  have he : corr a s v N χ f = (χ (posNat u.d):ℂ) * ∑ x, G x := by
    rw [corr,box_sum (by omega : 2*N < M) G hs,mul_sum]
    refine sum_congr rfl fun z hz => ?_
    have hx : 2*u.extent N < M := by have := (u.extent_bounds N).2; omega
    dsimp only [G]
    rw [u.clip_eq χ hz,pad_clip hx,project_back u.w hw hz,
      u.fence_on (by omega : 2*N < M) hz,lift_values h f hz,one_mul,mul_assoc]
  exact he

theorem Axis.transfer (u : Axis a) (h : budget u.w s v * (N+1) < M)
    (χ : D →* Circle) (f : I → ℤ → ℂ) :
    ‖corr a s v N χ f‖ =
    ‖∑ x : Plane M, pad (u.extent N) M χ (project M u.w x) *
      (u.fence N x * liftForms M s v f x)‖ := by
  rw [u.transfer_eq h,norm_mul,Circle.norm_coe,one_mul]

theorem plane_norm (g : Plane M → ℂ) :
    ‖cmean g‖ = ‖∑ x, g x‖ / (M:ℝ)^2 := by
  rw [cmean,norm_div,Complex.norm_natCast,Fintype.card_prod,ZMod.card,Nat.cast_mul,sq]

end Pythagorean.Cube

