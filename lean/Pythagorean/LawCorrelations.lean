import Pythagorean.LawBound
import Pythagorean.SquareAnnihilation
import Pythagorean.LawOrthogonal

/-!
# Conditional correlation costs under a prescribed conditional law
-/

noncomputable section

namespace Pythagorean.RelativeSquare

open Filter MeasureTheory Set Relative Spectrum Joint
open scoped Topology

variable {ι X Y : Type} {U : MeasurableSpace X} {V : MeasurableSpace Y}
  [m : MeasurableSpace X] [n : MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {π : Y → X}
  (T : Action μ) {S : Action ν} (w : Family ι) (hu : U ≤ m) (b : Test μ)

def cost (p q : Param) : ℝ :=
  ‖project hu ((b.act T (w.r q)).times (b.act T (w.r p)).v)‖

theorem cost_sq (p q : Param) :
    (cost T w hu b p q)^2 =
      ∫ x, (coeff μ U (b.act T (w.r p)).v (b.act T (w.r q)).v x)^2 ∂μ := by
  let v := b.act T (w.r p)
  let z := b.act T (w.r q)
  have he : ⇑(project hu (z.times v.v)) =ᵐ[μ] coeff μ U v.v z.v :=
    (project_apply hu _).trans (condExp_congr_ae (z.times_apply v.v))
  rw [cost,sq_integral]
  exact integral_congr_ae (he.mono fun _ h => congrArg (fun y => y^2) h)

theorem cost_zero [StandardBorelSpace X] (hc : Family.ClosedFactor T w U)
    (hs : ScalarLimit w.u w.lim w.r) (hb : Centered μ U (⇑b.v)) :
    Tendsto (fun i => doubleMean (w.u i) (cost T w hu b)) w.lim (𝓝 0) := by
  apply Family.doubleMean_norm_zero
  simp only [doubleMean,cost_sq]
  exact double_limit (square hu μ) hc.2.1 b w hc hs hb b

theorem controlled_translates (hp : MeasurePreserving π ν μ)
    (he : ∀ q, ∀ᵐ y ∂ν, π (S.T q y) = T.T q (π y))
    (h : PreservesLaw ν μ π V U) :
    Majorized ν id (Family.translates w S (⇑b.v ∘ π)) V (cost T w hu b) := by
  intro p q A ha
  let t := b.act T (w.r p)
  let z := b.act T (w.r q)
  have hx : (fun y => Family.translates w S (⇑b.v ∘ π) p y *
      Family.translates w S (⇑b.v ∘ π) q y) =ᵐ[ν] fun y => (z.times t.v) (π y) := by
    filter_upwards [he (w.r p),he (w.r q),
      hp.quasiMeasurePreserving.ae (z.times_apply t.v),
      hp.quasiMeasurePreserving.ae (b.act_apply T (w.r p)),
      hp.quasiMeasurePreserving.ae (b.act_apply T (w.r q))] with y h₁ h₂ h₃ h₄ h₅
    simp only [Family.translates,Function.comp_apply,h₁,h₂,h₃,t,z,h₄,h₅]
  exact (integral_congr_ae (ae_restrict_of_ae hx)).trans_le
    (h.test_bound hp hu ha (z.times t.v))

end Pythagorean.RelativeSquare

