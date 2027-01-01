import Pythagorean.LabelMetric

/-!
# Project the simultaneous metric identities back to the joining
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
    {ψ : Space A → k.V}

theorem rigid (r : Represents k.ζ (k.M hs hp hc) ψ) :
    ∀ᵐ y ∂k.weighted, k.Rigid ψ y := by
  haveI := k.weighted_prob hs hp hc
  have hh : ∀ᵐ d ∂k.weighted, ∀ᵐ y ∂column A P d, k.Rigid ψ y := by
    have he (q : D) := Measure.ae_ae_of_ae_comp (μ := k.weighted) (κ := column A P)
      (p := fun y => Enumeration.Corresponds k.tuples k.tuples y (shift A P q y) (k.moving q y))
      (by rw [k.weighted_stationary]; exact k.shift_corresponds hs hp hc q)
    filter_upwards [k.weighted_ac.ae_le (k.squares hs hp hc),k.in_event,
      ae_all_iff.mpr he] with d hd ht hh
    obtain ⟨h,b,hq⟩ := hd ht
    have hv (q : D) := (h.mp q).quasiMeasurePreserving.ae
      ((k.component_operators hs hp hc h b hq r .first .second).and
       (k.component_operators hs hp hc h b hq r .second .first))
    filter_upwards [ae_all_iff.mpr hv,ae_all_iff.mpr hh] with y hy hz
    refine k.rigid_of_motion ψ (F := b.op .second .first) (G := b.op .first .second)
      (markov_bound _ _) (markov_bound _ _) ?_
    intro q t ht
    have hm := (hz q).into t ht
    have h₁ := (hy q).1 _ hm
    have h₂ := (hy q).2 _ hm
    unfold orbitPoint
    rw [← k.shift_project,← k.shift_project]
    exact ⟨h₁.symm,h₂.symm⟩
  have he := Measure.ae_comp_of_ae_ae (κ := column A P) (k.rigid_meas ψ r.meas) hh
  rwa [k.weighted_stationary] at he

theorem Rigid.test {k : Kind A P} {ψ : Space A → k.V} {y : Three A.X} (h : k.Rigid ψ y)
    (hr : k.Regular y) {t s : Tuple} (ht : k.matched y t) (hs : k.matched y s) (q r : D) :
    k.testMetric ψ y t s q r := by
  obtain ⟨n,rfl⟩ := hr.complete _ ht
  obtain ⟨m,rfl⟩ := hr.complete _ hs
  exact h n m ht hs q r

end Kind
end Pythagorean.Codes

