import Pythagorean.PolarLimits
import Pythagorean.ClusterBound
import Pythagorean.ScalarEscape

/-!
# A nonzero limiting target implies finite local ambiguity for a complex equation
-/

noncomputable section

namespace Pythagorean.Commuting

open Set Filter Local Bohr Labels Sieve Successive
open scoped Topology

variable {P : Ultrafilter Five} {E : Set Param} {f : D → ℂˣ} {v : ℂ}

theorem Target.hits (h : Target f weights P E v) (hv : v ≠ 0)
    (χ : ℂˣ →* Circle) (φ : ℂ → ℂ) (he : ∀ z : ℂˣ, φ z = (χ z:ℂ))
    (hc : ContinuousAt φ v) : Hits P E (χ ∘ f) (χ (Units.mk0 v hv)) := by
  intro ε hε
  obtain ⟨δ,hδ,hd⟩ := Metric.continuousAt_iff.mp hc ε hε
  apply (h δ hδ).mono
  rintro p ⟨hp,hh⟩
  refine ⟨hp,le_of_not_gt fun h' => hh.not_gt ?_⟩
  have ht := hd (show dist (rhs f p) v < δ by rwa [dist_eq_norm])
  change dist (φ (f (legTwo p))) (φ (Units.mk0 v hv)) < ε at ht
  rw [he,he] at ht
  exact ht

theorem Target.limits (h : Target f weights P E v) (hv : v ≠ 0)
    (hp : (P : Filter Five) ≤ five) (ha : Cancellation) (he : ¬ Rare weights P E)
    (hf : FiniteDefect f) : Limits f := by
  apply polar_limits
  · apply Hits.finite_clusters hp ha he hf direction (a := direction (Units.mk0 v hv))
    exact h.hits hv direction (fun x => x / (‖x‖:ℂ)) (fun _ => rfl)
      (continuousAt_id.div (Complex.continuous_ofReal.continuousAt.comp continuousAt_id.norm)
        (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hv)))
  intro t
  apply Hits.finite_clusters hp ha he hf (absPhase t) (a := absPhase t (Units.mk0 v hv))
  refine h.hits hv (absPhase t) (fun x => (Circle.exp (t * Real.log ‖x‖):ℂ)) (fun _ => rfl) ?_
  have hc : Continuous (fun z : Circle => (z:ℂ)) := continuous_subtype_val
  exact hc.continuousAt.comp (Circle.exp.continuous.continuousAt.comp
    (continuousAt_const.mul (continuousAt_id.norm.log (norm_ne_zero_iff.mpr hv))))

theorem Row.limits {a b c : ℂ} (h : Row f E a b c) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hp : (P : Filter Five) ≤ five) (hcan : Cancellation) (ht : RotationTest weights P)
    (hd : FiniteDefect f) (he : ¬ Rare weights P E) (hi : (range f).Infinite) :
    Limits f :=
  (h.target ha hb ht hd he hi).limits (div_ne_zero (neg_ne_zero.mpr hc) hb) hp hcan he hd

end Pythagorean.Commuting

