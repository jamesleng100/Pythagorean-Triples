import Pythagorean.ComponentInvariant
import Pythagorean.ComponentCosts

/-!
# First-leg means on invariant events of the components
-/

noncomputable section

namespace Pythagorean.Components

open Filter MeasureTheory Set Joint RelativeSquare Spectrum Sieve Successive
open scoped Topology

variable {X : Type} [m : MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {T : Action μ} {f : X → ℝ}

theorem first_centered (hs : Cube.Structure) {v : Lp ℝ 2 μ}
    (hf : Integrable f μ) (hv : ⇑v =ᵐ[μ] f) (hz : Centered μ (invariants T) f) :
    Tendsto (fun i => T.koopman.avg (weights i) legOne v) five (𝓝 0) := by
  have h := haar_scalar (first_haar hs)
  obtain ⟨g,hg⟩ := T.koopman.strong_limit h v
  have he := conditional_expectation (T.koopman.fixed_limit h hg) hg hf hv
  have h₀ : g = 0 := Lp.ext ((he.trans (hz.condExp_zero (invariants_le T) hf)).trans
    (Lp.coeFn_zero ℝ 2 μ).symm)
  exact h₀ ▸ hg

def firstAverage (τ : D → X → X) (f : X → ℝ) (w : Weights) (x : X) :=
  w.mean fun p => f (τ (legOne p) x)

theorem first_apply (T : Action μ) {v : Lp ℝ 2 μ} (hv : ⇑v =ᵐ[μ] f) (w : Weights) :
    ⇑(T.koopman.avg w legOne v) =ᵐ[μ] firstAverage T.T f w := by
  let g (p : Param) := (w.mass p).toReal • T.koopman.T (legOne p) v
  have he (p : w.shapes) : ∀ᵐ x ∂μ, g p x =
      (w.mass p).toReal * f (T.T (legOne p) x) := by
    filter_upwards [Lp.coeFn_smul (w.mass p).toReal (T.koopman.T (legOne p) v),
      T.koopman_apply (legOne p) v,(T.preserves (legOne p)).quasiMeasurePreserving.ae hv]
      with x h₁ h₂ h₃
    simp only [g,h₁,Pi.smul_apply,h₂,Function.comp_apply,h₃,smul_eq_mul]
  change ⇑(∑ p ∈ w.shapes, g p) =ᵐ[μ] _
  filter_upwards [Lp.coeFn_fun_finsetSum w.shapes g,ae_all_iff.mpr he] with x hx hy
  rw [hx]
  exact Finset.sum_congr rfl fun p hp => hy ⟨p,hp⟩

theorem first_integral {v : Lp ℝ 2 μ} (hv : ⇑v =ᵐ[μ] f)
    (ht : Tendsto (fun i => T.koopman.avg (weights i) legOne v) five (𝓝 0)) :
    Tendsto (fun i => ∫ x, |firstAverage T.T f (weights i) x| ∂μ) five (𝓝 0) := by
  have hh := ht.norm
  rw [norm_zero] at hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh
    (fun _ => integral_nonneg fun _ => abs_nonneg _) fun i => ?_
  refine le_trans (le_of_eq ?_) (integral_le_norm _)
  exact integral_congr_ae ((first_apply T hv (weights i)).symm.mono fun _ h => congrArg abs h)

theorem fixed_bound (T : Action μ) {A : Set X}
    (ha : ∀ q, T.T q ⁻¹' A =ᵐ[μ] A) (hf : Integrable f μ) (w : Weights) :
    |∫ x in A, f x ∂μ| ≤ ∫ x, |firstAverage T.T f w x| ∂μ := by
  let g (p : Param) := f ∘ T.T (legOne p)
  have hi (p) : Integrable (g p) μ := (T.preserves _).integrable_comp_of_integrable hf
  have he (p) : (∫ x in A, g p x ∂μ) = ∫ x in A, f x ∂μ := by
    rw [← setIntegral_congr_set (ha (legOne p))]
    exact (T.preserves (legOne p)).setIntegral_preimage_emb (T.embedding _) f A
  have hh : (∫ x in A, firstAverage T.T f w x ∂μ) = ∫ x in A, f x ∂μ := by
    refine (w.integral_mean (fun p => (hi p).integrableOn)).trans ?_
    simp only [he,Weights.mean_const]
  rw [← hh,← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  simp only [Real.norm_eq_abs]
  exact setIntegral_le_integral (w.integrable_mean hi).abs
    (Eventually.of_forall fun _ => abs_nonneg _)

theorem component_vanishes [StandardBorelSpace X] (hs : Cube.Structure)
    (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1) (hz : Centered μ (invariants T) f) :
    ∀ᵐ x ∂μ, ∀ S : Action (component T x), S.T = T.T →
      ∀ A, (∀ q, T.T q ⁻¹' A =ᵐ[component T x] A) → (∫ y in A, f y ∂component T x) = 0 := by
  have hi : Integrable f μ := bounded_int hf hb
  obtain ⟨b,he⟩ := bounded_rep hi ⟨1,Eventually.of_forall hb⟩
  have ht := first_integral he (first_centered hs hi he hz)
  have hm (i) : Measurable (fun x => |firstAverage T.T f (weights i) x|) :=
    (mean_measurable (weights i) (g := fun p x => f (T.T (legOne p) x))
      (fun p => hf.comp (T.preserves _).measurable)).abs
  have hh (i x) : |firstAverage T.T f (weights i) x| ≤ 1 :=
    ((weights i).abs_mean _).trans (((weights i).mean_mono (g := fun _ => 1)
      (fun _ => hb _)).trans_eq ((weights i).mean_const _))
  filter_upwards [localize (invariants_le T) fatou_five hm (fun _ _ => abs_nonneg _) hh ht]
    with x hx S hS A hA
  obtain ⟨P,_,hp⟩ := hx
  have h₀ : |∫ y in A, f y ∂component T x| ≤ 0 := by
    apply le_of_tendsto_of_tendsto tendsto_const_nhds hp
    exact Eventually.of_forall fun i => by
      rw [← hS] at hA
      have h := fixed_bound S hA (bounded_int hf hb) (weights i)
      rw [hS] at h
      exact h
  exact abs_nonpos_iff.mp h₀

end Pythagorean.Components

