import Pythagorean.TransitionSection

/-!
# The transition is an average of the partner map over a column

The exceptional set can be taken uniformly in the input label, since
the labels over an individual point form a countable set.
-/

noncomputable section

namespace Pythagorean.Codes

open Components Cross MeasureTheory ProbabilityTheory Filter Sating Successive TopologicalSpace
open scoped ENNReal

variable {A : System} {P : Ultrafilter Five}

variable [Nonempty A.X]

namespace Kind

variable (k : Kind A P)


def send (i j : Position) (c : Name) (y : Three A.X) : Space A :=
  (input j y, k.partner i j y c)

theorem send_meas (i j : Position) (c : Name) : Measurable (k.send i j c) :=
  (Ground.wrap_meas.comp (view_meas j)).prodMk
    (k.partner_meas i j measurable_id measurable_const)

namespace CompatibleLaw

variable {k} {ρ : Measure (Three A.X)} [IsProbabilityMeasure ρ] (h : k.CompatibleLaw ρ)
  (i j : Position) (f : Cross.Space k.ζ)

theorem op_average :
    ∀ᵐ y ∂ρ, ∀ c, k.present (i.view y) c →
      h.op i j f (input i y,c) =
        ∫ z, f (k.send i j c z) ∂conditional ρ (observed A.closed.1 i) y := by
  have hm (n : ℕ) : Measurable[A.U.comap i.view,inferInstance] (k.source i n) :=
    (k.ground.meas n).comp (input_base i)
  have he (n : ℕ) := known (μ := ρ) (observed A.closed.1 i) (hm n)
  filter_upwards [h.regular,ae_all_iff.mpr (fun n => h.project_mean i j n f),ae_all_iff.mpr he]
    with y hy ht hv c hc
  have hg : k.ground.keep (input i y) c := ⟨hc,hy.full i c hc⟩
  obtain ⟨n,hn,hc'⟩ := k.ground.fresh_cover (k.ground_full _) hg
  change k.source i n y = c at hc'
  rw [← hc',ht n hn]
  apply integral_congr_ae
  filter_upwards [hv n] with z hz
  change f (k.send i j (k.source i n z) z) = _
  rw [hz]

theorem op_slot :
    ∀ᵐ x ∂A.μ, ∀ c, k.present x c →
      h.op i j f (⟨x⟩,c) = ∫ z, f (k.send i j c z) ∂slotLaw A.closed.1 ρ i x := by
  refine transfer_ae (h.marginal i) ?_
  filter_upwards [h.op_average i j f] with y hy c hc
  rw [slot_at]
  exact hy c hc

end CompatibleLaw
end Kind
end Pythagorean.Codes

