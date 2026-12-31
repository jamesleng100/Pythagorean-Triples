import Pythagorean.LocalContinuity
import Pythagorean.SeparateCharacters

/-!
# Local invariance on a finite tuple of characters
-/

noncomputable section

namespace Pythagorean.Local

open Set Metric CompactCharacters UnitAddTorus Filter Successive Sieve Spectrum Spectrum.Polynomial
open scoped Topology

variable {I : Type} [Fintype I] (η : D →* (I → Torus)) (n : I → ℤ)

def coords (q : D) : UnitAddTorus I := fun i => (η q i).toAdd

theorem character_mul (q r : D) :
    mFourier n (coords η (q*r)) = mFourier n (coords η q) * mFourier n (coords η r) := by
  have h : coords η (q*r) = coords η q + coords η r := by unfold coords; rw [map_mul]; rfl
  simp only [h,mFourier,ContinuousMap.coe_mk,Pi.add_apply,fourier_apply,smul_add,
    AddCircle.toCircle_add,Circle.coe_mul,Finset.prod_mul_distrib]

theorem character_norm (q : D) : ‖mFourier n (coords η q)‖ = 1 := by
  simp only [mFourier,ContinuousMap.coe_mk,norm_prod,fourier_apply,Circle.norm_coe,
    Finset.prod_const_one]

def character : D →* Circle where
  toFun q := ⟨_,mem_sphere_zero_iff_norm.mpr (character_norm η n q)⟩
  map_one' := by
    apply Subtype.ext
    have hh : coords η 1 = 0 := by unfold coords; rw [map_one]; rfl
    change mFourier n (coords η 1) = (1:ℂ)
    simp only [hh,mFourier,ContinuousMap.coe_mk,Pi.zero_apply,fourier_eval_zero,
      Finset.prod_const_one]
  map_mul' q r := Subtype.ext (character_mul _ _ _ _)

def shift (f : C(UnitAddTorus I,ℂ)) (q : D) (w : Weights) : ℂ :=
  ∑ p ∈ w.shapes, (w.mass p).toReal •
    (f (coords η (legTwo p)) - f (coords η (q*legTwo p)))

theorem shift_monomial (q : D) (w : Weights) :
    shift η (mFourier n) q w = (1-(character η n q:ℂ)) *
       (average w legTwo).symbol (asFreq (character η n)) := by
  simp only [shift,symbol,average,Finset.mul_sum,character_mul]
  apply Finset.sum_congr rfl
  intro p _
  change _ = (1-mFourier n (coords η q)) *
    ((w.mass p).toReal • mFourier n (coords η (legTwo p)))
  rw [Complex.real_smul,Complex.real_smul]
  ring

variable {P : Ultrafilter Five}

def Stable (η : D →* (I → Torus)) (P : Ultrafilter Five) (f : C(UnitAddTorus I,ℂ)) : Prop :=
  Tendsto (fun j : D × Five => shift η f j.1 (weights j.2))
    (near.curry (P : Filter Five)) (𝓝 0)

theorem shift_polynomial (hp : (P : Filter Five) ≤ five) (ha : Cancellation)
    {f : C(UnitAddTorus I,ℂ)} (hf : f ∈ Submodule.span ℂ (range mFourier)) : Stable η P f := by
  induction hf using Submodule.span_induction with
  | mem f hh =>
    obtain ⟨m,rfl⟩ := hh
    simpa only [Stable,shift_monomial] using for_second hp ha (character η m)
  | zero => simp [Stable,shift,tendsto_const_nhds]
  | add f g _ _ h₁ h₂ =>
    unfold Stable at *
    simpa only [shift,ContinuousMap.add_apply,add_sub_add_comm,smul_add,Finset.sum_add_distrib,
      add_zero] using h₁.add h₂
  | smul z f _ hh =>
    unfold Stable at *
    simpa only [shift,ContinuousMap.smul_apply,smul_eq_mul,Complex.real_smul,
      ← mul_sub,Finset.mul_sum,mul_zero,mul_left_comm z] using hh.const_mul z

end Pythagorean.Local

