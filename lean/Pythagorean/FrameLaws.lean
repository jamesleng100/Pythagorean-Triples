import Pythagorean.FramePull
import Pythagorean.PhaseLaw
import Pythagorean.TransitionMean

/-!
# Measurable multiplication and pullback constants
-/

noncomputable section

namespace Pythagorean.Codes

open Components Cross MeasureTheory ProbabilityTheory Filter Sating Successive TopologicalSpace
open scoped ENNReal

variable {A : System} {P : Ultrafilter Five}

variable [Nonempty A.X]

namespace Kind

variable (k : Kind A P)

open Relations Frames

variable {I : Type} (ψ : Space A → k.V)



variable {k ψ} {b : Pattern I k.V}

namespace Book

variable (d : k.Book ψ b)

open Lines Pattern

variable {d} {p : b.Pins}

namespace Lift

variable (l : d.Lift p)

variable [Countable I] [Countable p.Z] [m : MeasurableSpace p.Z] [MeasurableSingletonClass p.Z]

theorem image_meas (q : D) (z : p.Z) :
    Measurable[A.U,m] (fun x => p.R (l.h q x) z) := by
  letI : MeasurableSpace A.X := A.U
  exact p.action_meas (u := l.h q) (l.meas q) z

theorem known_image (q : D) (z : p.Z) :
    ∀ᵐ x ∂A.μ, ∀ᵐ y ∂state A x, p.R (l.h q y) z = p.R (l.h q x) z := by
  have he (t : p.Z) := known_event (μ := A.μ) A.closed.1
    (l.image_meas q z (measurableSet_singleton t))
  filter_upwards [ae_all_iff.mpr he] with x hx
  exact (hx (p.R (l.h q x) z)).mono fun _ h => h.mpr rfl

theorem twist_phase (q : D) (z : p.Z) :
    ∃ w : A.X → Circle, Measurable[A.U,inferInstance] w ∧ ∀ᵐ x ∂A.μ,
      d.phase p z (A.T.T q x) = w x * d.phase p (p.R (l.h q x) z) x := by
  let f (x : A.X) := d.phase p z (A.T.T q x) / d.phase p (p.R (l.h q x) z) x
  have hm : Measurable f := ((d.phase_meas p z).comp (A.T.preserves q).measurable).div
    (Pythagorean.Labels.measurable_lookup ((l.image_meas q z).mono A.closed.1 le_rfl) (d.phase_meas p))
  have hh : ∀ᵐ x ∂A.μ, Flat (state A x) f := by
    filter_upwards [l.phase_pull q,l.known_image q z] with x hx ht
    obtain ⟨c,hc⟩ := hx z
    refine ⟨c,?_⟩
    filter_upwards [hc,ht] with y hy hv
    unfold f
    rw [hv,div_eq_iff_eq_mul]
    exact hy
  obtain ⟨w,hw,he⟩ := base_phase A.closed.1 hm hh
  exact ⟨w,hw,he.mono fun _ h => div_eq_iff_eq_mul.mp h⟩

open Pythagorean.Labels

def law : LineLaw A.T p.R l.h (d.phase p) A.U := by
  let v (z t : p.Z) := (d.product_phase p z t).choose
  let w (q : D) (z : p.Z) := (l.twist_phase q z).choose
  refine ⟨v,w,?_,fun z t => (d.product_phase p z t).choose_spec.1,
    fun q z => (l.twist_phase q z).choose_spec.1,l.image_meas,?_,?_⟩
  · exact (measurable_pi_lambda _ (d.phase_meas p)).comap_le
  · exact ae_all_iff.mpr fun z => ae_all_iff.mpr fun t => (d.product_phase p z t).choose_spec.2
  exact fun q => ae_all_iff.mpr fun z => (l.twist_phase q z).choose_spec.2

end Lift

end Book

end Kind
end Pythagorean.Codes

