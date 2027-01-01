import Pythagorean.LabelJoining
import Pythagorean.LabelOrbit
import Pythagorean.LabelUnitary
import Pythagorean.TransitionGeometry

/-!
# Time acts by fixed isometries on the representing space
-/

noncomputable section

namespace Pythagorean.Codes

open Components Cross MeasureTheory ProbabilityTheory Filter Sating Successive TopologicalSpace
open scoped ENNReal

variable {A : System} {P : Ultrafilter Five}

variable [Nonempty A.X]

namespace Kind

variable (k : Kind A P)


variable (hs : Cube.Structure) (hp : (P : Filter Five) ≤ five) (hc : A.Sated P)

abbrev timePull (q : D) := lift (k.time_preserves hs hp hc q)

theorem pull_mul (q t : D) (v : k.V) :
    k.timePull hs hp hc (q*t) v = k.timePull hs hp hc t (k.timePull hs hp hc q v) := by
  unfold timePull
  rw [← lift_comp]
  apply Lp.ext
  refine (lift_apply _ _).trans (EventuallyEq.trans ?_ (lift_apply _ _).symm)
  filter_upwards [k.time_mul hs hp hc q t] with w hw
  exact congrArg (fun z => v z) hw

theorem pull_one (v : k.V) : k.timePull hs hp hc 1 v = v := by
  apply Lp.ext
  refine (lift_apply _ _).trans ?_
  filter_upwards [k.time_one hs hp hc] with w hw
  exact congrArg (fun z => v z) hw

def uTime (q : D) : k.V ≃ᵢ k.V where
  toFun := k.timePull hs hp hc q⁻¹
  invFun := k.timePull hs hp hc q
  left_inv v := by rw [← k.pull_mul,inv_mul_cancel,k.pull_one]
  right_inv v := by rw [← k.pull_mul,mul_inv_cancel,k.pull_one]
  isometry_toFun := (Lp.compMeasurePreservingₗᵢ ℂ _ (k.time_preserves hs hp hc q⁻¹)).isometry

def U : D →* (k.V ≃ᵢ k.V) where
  toFun := k.uTime hs hp hc
  map_one' := by
    apply IsometryEquiv.ext
    intro v
    change k.timePull hs hp hc (1:D)⁻¹ v = v
    rw [inv_one,k.pull_one]
  map_mul' q t := by
    apply IsometryEquiv.ext
    intro v
    change k.timePull hs hp hc (q*t)⁻¹ v =
      k.timePull hs hp hc q⁻¹ (k.timePull hs hp hc t⁻¹ v)
    rw [mul_inv_rev,k.pull_mul]

theorem u_zero (q : D) : k.U hs hp hc q 0 = 0 :=
  map_zero (k.timePull hs hp hc q⁻¹)

theorem vector_time {ψ : Space A → k.V} (r : Represents k.ζ (k.M hs hp hc) ψ) (q : D) :
    ∀ᵐ x ∂A.μ, ∀ c, k.present x c →
      ψ (⟨A.T.T q x⟩,k.advance q x c) = k.U hs hp hc q (ψ (⟨x⟩,c)) := by
  letI := k.separable
  have hw := k.weighted_compatible hs hp hc
  have he := time_motion (hw.preserves .first) (hw.preserves .second) r
    (k.time_preserves hs hp hc q) (k.time_preserves hs hp hc q⁻¹)
    (k.time_inverse hs hp hc q) (k.shift_labels hs hp hc q)
    (k.shift_project q .first) (k.shift_project q .second)
  exact k.on_labels he

end Kind
end Pythagorean.Codes

