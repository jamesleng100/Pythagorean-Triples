import Pythagorean.Unitary
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# Twisting a real orthogonal action by a character

The two real coordinates suffice to implement the rotation and to
recover the real part of a twisted spectral coefficient.
-/

noncomputable section

namespace Pythagorean.Spectrum

open scoped InnerProductSpace

abbrev Double (V : Type) := WithLp 2 (V × V)

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

namespace Twisted

def embed (v : V) : Double V := WithLp.toLp 2 (v,0)

theorem ext {v w : Double V} (hf : v.fst = w.fst) (hs : v.snd = w.snd) : v = w :=
  (WithLp.equiv 2 (V × V)).injective (Prod.ext hf hs)

def turn (z : Circle) (v : Double V) : Double V := WithLp.toLp 2
  ((z:ℂ).re • v.fst - (z:ℂ).im • v.snd, (z:ℂ).im • v.fst + (z:ℂ).re • v.snd)

theorem unit_circle (z : Circle) : (z:ℂ).re^2 + (z:ℂ).im^2 = 1 := by
  simpa only [Complex.sq_norm,Complex.normSq_apply,sq,one_mul] using
    congrArg (fun x : ℝ => x^2) (Circle.norm_coe z)

theorem turn_inner (z : Circle) (v w : Double V) :
    ⟪turn z v,turn z w⟫_ℝ = ⟪v,w⟫_ℝ := by
  simp only [WithLp.prod_inner_apply,WithLp.ofLp_fst,WithLp.ofLp_snd,turn,
    WithLp.toLp_fst,WithLp.toLp_snd,inner_sub_left,inner_sub_right,inner_add_left,
    inner_add_right,real_inner_smul_left,real_inner_smul_right]
  linear_combination (⟪v.fst,w.fst⟫_ℝ + ⟪v.snd,w.snd⟫_ℝ) * unit_circle z

theorem turn_mul (a b : Circle) (v : Double V) : turn (a*b) v = turn a (turn b v) := by
  apply ext <;>
    simp only [turn,WithLp.toLp_fst,WithLp.toLp_snd,Circle.coe_mul,
      Complex.mul_re,Complex.mul_im] <;> module

theorem turn_one (v : Double V) : turn 1 v = v := by
  apply ext <;> simp [turn]

end Twisted

namespace Unitary

open Twisted

variable (S : Unitary V) (γ : D →* Circle)

def pairMap (q : D) (v : Double V) : Double V :=
  WithLp.toLp 2 (S.T q v.fst,S.T q v.snd)

theorem pair_turn (q : D) (a : Circle) (v : Double V) :
    S.pairMap q (turn a v) = turn a (S.pairMap q v) := by
  apply Twisted.ext <;> simp [pairMap,turn]

def twistedMap (q : D) : Double V →ₗᵢ[ℝ] Double V where
  toFun v := turn (γ q) (S.pairMap q v)
  map_add' v w := by
    apply Twisted.ext <;> simp [pairMap,turn,smul_add] <;> abel
  map_smul' c v := by
    apply Twisted.ext <;> simp [pairMap,turn] <;> module
  norm_map' v := by
    change ‖turn (γ q) (S.pairMap q v)‖ = ‖v‖
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,turn_inner]
    simp only [WithLp.prod_inner_apply,WithLp.ofLp_fst,WithLp.ofLp_snd,pairMap,
      WithLp.toLp_fst,WithLp.toLp_snd,LinearIsometry.inner_map_map]

def twist : Unitary (Double V) where
  T := S.twistedMap γ
  one v := by
    change turn (γ 1) (S.pairMap 1 v) = v
    rw [map_one,turn_one]
    apply Twisted.ext <;> simp [pairMap,S.one]
  mul q r v := by
    change turn (γ (q*r)) (S.pairMap (q*r) v) =
      turn (γ q) (S.pairMap q (turn (γ r) (S.pairMap r v)))
    rw [map_mul,turn_mul,S.pair_turn]
    have he : S.pairMap (q*r) v = S.pairMap q (S.pairMap r v) := by
      apply Twisted.ext <;> simp [pairMap,S.mul]
    rw [he]

theorem twist_coefficient (q r : D) (v : V) :
    ⟪(S.twist γ).T q (embed v),(S.twist γ).T r (embed v)⟫_ℝ =
      (γ (q/r):ℂ).re * ⟪S.T q v,S.T r v⟫_ℝ := by
  rw [(S.twist γ).coefficient,S.coefficient]
  change ⟪turn (γ (q/r)) (S.pairMap (q/r) (embed v)),embed v⟫_ℝ = _
  simp [WithLp.prod_inner_apply,turn,pairMap,embed,real_inner_smul_left]

theorem untwist (q : D) (v : Double V) :
    S.T q v.fst = (γ q:ℂ).re • ((S.twist γ).T q v).fst +
        (γ q:ℂ).im • ((S.twist γ).T q v).snd := by
  have hh : turn (γ q)⁻¹ ((S.twist γ).T q v) = S.pairMap q v := by
    change turn (γ q)⁻¹ (turn (γ q) (S.pairMap q v)) = _
    rw [← turn_mul,inv_mul_cancel,turn_one]
  simpa [pairMap,turn,Circle.coe_inv_eq_conj] using congrArg WithLp.fst hh.symm

end Unitary

end Pythagorean.Spectrum

