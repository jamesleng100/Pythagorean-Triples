import Pythagorean.LabelShift

/-!
# Pointwise action laws for almost every fibre of labels
-/

noncomputable section

namespace Pythagorean

open MeasureTheory Filter Set

namespace Enumeration

variable {X I : Type} [MeasurableSpace X] [MeasurableSpace I] [StandardBorelSpace I] {μ : Measure X} (b : Enumeration X I)

theorem all_entries {p : X × I → Prop} (hh : ∀ᵐ x ∂μ, b.Full x) (h : ∀ᵐ w ∂b.lift μ, p w) :
    ∀ᵐ x ∂μ, ∀ c, b.keep x c → p (x,c) := by
  rw [lift,Measure.ae_sum_iff] at h
  have he (n : ℕ) : ∀ᵐ x ∂μ, x ∈ b.domain n → p (b.graph n x) := by
    refine (ae_restrict_iff' (b.domain_meas n)).mp ?_
    have hp : MeasurePreserving (b.graph n) (μ.restrict (b.domain n))
        ((μ.restrict (b.domain n)).map (b.graph n)) := ⟨b.graph_meas n,rfl⟩
    exact hp.quasiMeasurePreserving.ae (h n)
  filter_upwards [hh,ae_all_iff.mpr he] with x hx ht c hc
  obtain ⟨n,hn,hw⟩ := b.fresh_cover hx hc
  rw [← hw]
  exact ht n hn

end Enumeration
end Pythagorean

namespace Pythagorean.Codes

open Components Cross MeasureTheory ProbabilityTheory Filter Sating Successive TopologicalSpace
open scoped ENNReal

variable {A : System} {P : Ultrafilter Five}

variable [Nonempty A.X]

namespace Kind

variable (k : Kind A P)


theorem on_labels {p : Space A → Prop} (h : ∀ᵐ w ∂k.ζ, p w) :
    ∀ᵐ x ∂A.μ, ∀ c, k.present x c → p (⟨x⟩,c) :=
  k.lines.all_entries k.line_cover (k.ground_preserving.quasiMeasurePreserving.ae h)

theorem from_labels {p : Space A → Prop} (hm : MeasurableSet {w | p w})
    (h : ∀ᵐ x ∂A.μ, ∀ c, k.present x c → p (⟨x⟩,c)) : ∀ᵐ w ∂k.ζ, p w := by
  rw [← k.ground_preserving.map_eq]
  refine (ae_map_iff k.ground_preserving.measurable.aemeasurable hm).mpr ?_
  exact k.lines.ae_lift (k.ground_preserving.measurable hm) h

theorem compare_labels {f g : Space A → Space A} (hf : Measurable f) (hg : Measurable g)
    (he : ∀ w, (f w).1 = (g w).1)
    (h : ∀ᵐ x ∂A.μ, ∀ c, k.present x c → (f (⟨x⟩,c)).2 = (g (⟨x⟩,c)).2) :
    ∀ᵐ w ∂k.ζ, f w = g w := by
  have hh := k.from_labels (p := fun w => (f w).2 = (g w).2) (measurableSet_eq_fun hf.snd hg.snd) h
  exact hh.mono fun w hw => Prod.ext (he w) hw

variable (hs : Cube.Structure) (hp : (P : Filter Five) ≤ five) (hc : A.Sated P)

include hs hp hc

theorem time_mul (q t : D) : ∀ᵐ w ∂k.ζ, k.time (q*t) w = k.time q (k.time t w) := by
  refine k.compare_labels (k.time_meas _) ((k.time_meas _).comp (k.time_meas _))
    (fun w => congrArg Ground.mk (A.T.mul q t w.1.point)) ?_
  filter_upwards [k.advances hs hp hc t,k.advances hs hp hc (q*t),
    (A.T.preserves t).quasiMeasurePreserving.ae (k.advances hs hp hc q)] with x ht h hq c hc'
  exact (ht.comp hq h hc').symm

theorem time_one : ∀ᵐ w ∂k.ζ, k.time 1 w = w := by
  refine k.compare_labels (k.time_meas _) measurable_id
    (fun w => congrArg Ground.mk (A.T.one w.1.point)) ?_
  filter_upwards [k.advances hs hp hc 1] with x hx c hc'
  obtain ⟨h,hm⟩ := hx.moves _ hc'
  exact hm.unique (move_id A x c) hx.state_map (hx.target _ h)
    (by rw [A.T.one]; exact hx.valid _ hc')

end Kind
end Pythagorean.Codes

