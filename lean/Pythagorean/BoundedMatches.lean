import Pythagorean.ReturnRatio

/-!
# Converting character convergence to ordinary convergence

Real coordinates are tested at all frequencies. On a bounded
interval this determines their limit.
-/

noncomputable section

namespace Pythagorean.Bohr

open CompactCharacters Filter Set
open scoped Topology

variable {G I : Type} [CommGroup G] {P : Ultrafilter I} {x : I → G} {b : G}

def circleCode : Circle →* Torus where
  toFun z := Multiplicative.ofAdd (wrap ((z:ℂ).arg / (2*Real.pi)))
  map_one' := by simp
  map_mul' := by
    have he (z : Circle) : AddCircle.toCircle (wrap ((z:ℂ).arg / (2*Real.pi))) = z := by
      change AddCircle.toCircle (T := (1:ℝ)) ((z:ℂ).arg / (2*Real.pi) : ℝ) = z
      rw [AddCircle.toCircle_apply_mk,div_one,mul_div_cancel₀ _ (by positivity),Circle.exp_arg]
    intro z w
    apply Multiplicative.toAdd.injective
    apply AddCircle.injective_toCircle one_ne_zero
    change AddCircle.toCircle (wrap _) = AddCircle.toCircle (wrap _ + wrap _)
    rw [AddCircle.toCircle_add,he,he,he]

theorem circle_decode (z : Circle) : AddCircle.toCircle (circleCode z).toAdd = z := by
  change AddCircle.toCircle (T := (1:ℝ)) ((z:ℂ).arg / (2*Real.pi) : ℝ) = z
  rw [AddCircle.toCircle_apply_mk,div_one,mul_div_cancel₀ _ (by positivity),Circle.exp_arg]

theorem Matches.circle (h : Matches P x b) (π : G →* Circle) :
    Tendsto (fun i => π (x i)) P (𝓝 (π b)) := by
  have ht : Tendsto (fun i => (circleCode (π (x i))).toAdd) P (𝓝 (circleCode (π b)).toAdd) :=
    h (circleCode.comp π)
  simpa only [Function.comp_def,circle_decode] using
    (AddCircle.continuous_toCircle.tendsto _).comp ht

theorem wrap_ext {x y : ℝ} (h : ∀ r : ℝ, wrap (r*x) = wrap (r*y)) : x = y := by
  by_contra hn
  let r := (1/2:ℝ)/(x-y)
  have ht : wrap (r*x - r*y) = 0 := by rw [map_sub,h,sub_self]
  obtain ⟨n,h₁⟩ := (wrap_zero _).mp ht
  rw [← mul_sub,show r * (x-y) = 1/2 from div_mul_cancel₀ _ (sub_ne_zero.mpr hn)] at h₁
  by_cases ha : n ≤ 0
  · linarith [show (n:ℝ) ≤ 0 by exact_mod_cast ha]
  have hb : 1 ≤ n := by omega
  linarith [show (1:ℝ) ≤ n by exact_mod_cast hb]

theorem Matches.real (h : Matches P x b) (f : G → ℝ)
    (hf : ∀ q r, f (q*r) = f q + f r) {C : ℝ} (hc : ∀ i, |f (x i)| ≤ C) :
    Tendsto (fun i => f (x i)) P (𝓝 (f b)) := by
  obtain ⟨a,_,ha⟩ := isCompact_Icc.ultrafilter_le_nhds (P.map (fun i => f (x i)))
    (le_principal_iff.mpr (show ∀ᶠ i in (P : Filter I), f (x i) ∈ Icc (-C) C from
      Eventually.of_forall fun i => abs_le.mp (hc i)))
  have ht : Tendsto (fun i => f (x i)) P (𝓝 a) := ha
  suffices a = f b by rwa [this] at ht
  apply wrap_ext
  intro r
  let χ : G →* Torus := {
    toFun g := Multiplicative.ofAdd (wrap (r * f g))
    map_one' := by
      have h₁ := hf 1 1
      rw [one_mul] at h₁
      rw [show f 1 = 0 by linarith,mul_zero,map_zero]
      rfl
    map_mul' g j := by rw [hf,mul_add,map_add]; rfl
  }
  exact tendsto_nhds_unique ((continuous_wrap.tendsto _).comp (ht.const_mul r))
    (show Tendsto (fun i => wrap (r*f (x i))) P (𝓝 (wrap (r*f b))) from h χ)

end Pythagorean.Bohr

