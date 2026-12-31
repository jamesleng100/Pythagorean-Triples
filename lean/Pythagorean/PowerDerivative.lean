import Mathlib

/-!
# The two possible complex exponents

On writing the first squared ratio as z, the second squared ratio is
1 - z. The derivative of the resulting equation identifies each
summand, and one more derivative identifies the exponent.
-/

noncomputable section

namespace Pythagorean.Local

open Filter Set Complex
open scoped Topology

def term (a t z : ℂ) := a * exp (t * log z)

def powerTest (a b c t z : ℂ) := term a t z + term b t (1-z) + c

def domain := {z : ℂ | z ∈ slitPlane ∧ 1-z ∈ slitPlane}

theorem domain_open : IsOpen domain :=
  isOpen_slitPlane.inter (isOpen_slitPlane.preimage (continuous_const.sub continuous_id))

variable {a b c t x : ℂ}

theorem term_derivative (a t : ℂ) (hx : x ∈ slitPlane) :
    HasDerivAt (term a t) (t * term a t x / x) x := by
  have hh := (((hasDerivAt_log hx).const_mul t).cexp).const_mul a
  rw [show a * (exp (t * log x) * (t * x⁻¹)) = t * term a t x / x by
    rw [term,div_eq_mul_inv]; ring] at hh
  exact hh

theorem test_derivative (a b c t : ℂ) (hx : x ∈ domain) :
    HasDerivAt (powerTest a b c t)
      (t * term a t x / x - t * term b t (1-x) / (1-x)) x := by
  have hh := (term_derivative b t hx.2).comp x ((hasDerivAt_id' x).const_sub 1)
  have he := ((term_derivative a t hx.1).add hh).add_const c
  simp only [mul_neg,mul_one,← sub_eq_add_neg] at he
  exact he

theorem identify_term (hx : x ∈ domain) (ht : t ≠ 0)
    (he : ∀ᶠ z in 𝓝 x, powerTest a b c t z = 0) :
    term a t x = -c*x := by
  have hd := test_derivative a b c t hx
  have hz : HasDerivAt (powerTest a b c t) 0 x :=
    (hasDerivAt_const x (0:ℂ)).congr_of_eventuallyEq he
  have h₀ := hd.unique hz
  have hi := slitPlane_ne_zero hx.1
  have hj := slitPlane_ne_zero hx.2
  rw [sub_eq_zero,div_eq_div_iff hi hj] at h₀
  rw [mul_assoc,mul_assoc t] at h₀
  have h₁ := mul_left_cancel₀ ht h₀
  have h₂ : term a t x + term b t (1-x) + c = 0 := he.self_of_nhds
  linear_combination h₁ + x*h₂

theorem identify_exponent (hx : x ∈ domain) (ht : t ≠ 0) (hc : c ≠ 0)
    (he : ∀ᶠ z in 𝓝 x, powerTest a b c t z = 0) : t = 1 := by
  have hh : term a t =ᶠ[𝓝 x] (fun z => -c*z) := by
    filter_upwards [domain_open.mem_nhds hx,he.eventually_nhds] with z hz he'
    exact identify_term hz ht he'
  have hd : HasDerivAt (term a t) (-c) x := by
    have hh' := (hasDerivAt_id' x).const_mul (-c)
    rw [mul_one] at hh'
    exact hh'.congr_of_eventuallyEq hh
  have hu := (term_derivative a t hx.1).unique hd
  rw [identify_term hx ht he,← mul_assoc,mul_div_cancel_right₀ _ (slitPlane_ne_zero hx.1)] at hu
  exact mul_right_cancel₀ (neg_ne_zero.mpr hc) (hu.trans (one_mul _).symm)

end Pythagorean.Local

