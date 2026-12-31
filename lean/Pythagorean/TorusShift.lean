import Pythagorean.TorusPolynomial

/-!
# Small translations of the second ratio on an arbitrary finite torus

The outer limit lets the translating rational approach one locally.
The innermost limit always uses the original weights.
-/

noncomputable section

namespace Pythagorean.Local

open Set CompactCharacters UnitAddTorus Filter Successive Sieve
open scoped Topology

variable {I : Type} [Fintype I] (η : D →* (I → Torus)) {P : Ultrafilter Five}

omit [Fintype I] in
theorem shift_norm (f : C(UnitAddTorus I,ℂ)) (q : D) (w : Weights) :
    ‖shift η f q w‖ ≤ ‖f‖ + ‖f‖ := by
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ p ∈ w.shapes, (w.mass p).toReal * (‖f‖ + ‖f‖) := by
      refine Finset.sum_le_sum fun p _ => ?_
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ENNReal.toReal_nonneg]
      exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
        (add_le_add (f.norm_coe_le_norm _) (f.norm_coe_le_norm _))) ENNReal.toReal_nonneg
    _ = _ := w.mean_const _

omit [Fintype I] in
theorem shift_sub (f g : C(UnitAddTorus I,ℂ)) (q : D) (w : Weights) :
    shift η (f-g) q w = shift η f q w - shift η g q w := by
  simp only [shift,ContinuousMap.sub_apply,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← smul_sub,sub_sub_sub_comm]

theorem shift_stable (hp : (P : Filter Five) ≤ five) (ha : Cancellation)
    (f : C(UnitAddTorus I,ℂ)) : Stable η P f := by
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  let S : Submodule ℂ C(UnitAddTorus I,ℂ) := Submodule.span ℂ (range mFourier)
  have hh : f ∈ closure (S : Set C(UnitAddTorus I,ℂ)) := by
    change f ∈ S.topologicalClosure
    rw [show S.topologicalClosure = ⊤ from span_mFourier_closure_eq_top]
    exact Submodule.mem_top
  obtain ⟨g,hg,hd⟩ := Metric.mem_closure_iff.mp hh (ε/4) (by positivity)
  rw [dist_eq_norm] at hd
  have he := shift_polynomial η hp ha (f := g) hg
  filter_upwards [Metric.tendsto_nhds.mp he (ε/2) (by positivity)] with j hj
  refine (dist_triangle _ (shift η g j.1 (weights j.2)) _).trans_lt ?_
  have hu := shift_norm η (f-g) j.1 (weights j.2)
  rw [shift_sub,← dist_eq_norm] at hu
  linarith

theorem small_translation (hp : (P : Filter Five) ≤ five) (ha : Cancellation)
    (f : C(UnitAddTorus I,ℝ)) :
    Tendsto (fun j : D × Five => (weights j.2).mean fun p =>
      f (coords η (legTwo p)) - f (coords η (j.1 * legTwo p)))
      (near.curry (P : Filter Five)) (𝓝 0) := by
  let g : C(UnitAddTorus I,ℂ) := ⟨_,Complex.continuous_ofReal.comp f.continuous⟩
  have h := (Complex.continuous_re.tendsto _).comp (shift_stable η hp ha g)
  rw [Complex.zero_re] at h
  refine h.congr' (Eventually.of_forall fun j => ?_)
  simp only [Function.comp_apply,shift,Complex.re_sum,Weights.mean,Complex.real_smul,
    Complex.mul_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.sub_re,g,ContinuousMap.coe_mk,
    Complex.ofReal_re]

end Pythagorean.Local

