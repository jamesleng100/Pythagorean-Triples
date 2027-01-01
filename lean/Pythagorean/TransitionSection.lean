import Pythagorean.TransitionMean
import Pythagorean.TransitionSlice
import Pythagorean.TransitionTest

/-!
# Finite sections of the transition between two positions

A section lives over just one event of the input sigma algebra. Even
for infinitely many labels, every lifted L² function is integrable there.
-/

noncomputable section

namespace Pythagorean.Codes

open Components Cross MeasureTheory ProbabilityTheory Filter Sating Successive TopologicalSpace
open scoped ENNReal

variable {A : System} {P : Ultrafilter Five}

variable [Nonempty A.X]

namespace Kind

variable (k : Kind A P)


variable {k} {ρ : Measure (Three A.X)}

namespace CompatibleLaw

variable (h : k.CompatibleLaw ρ) (i j : Position) (n : ℕ) (f : Cross.Space k.ζ)

abbrev op : Cross.Space k.ζ →L[ℂ] Cross.Space k.ζ :=
  markov (h.preserves i) (h.preserves j)

def readOut (i j : Position) (n : ℕ) (f : Cross.Space k.ζ) (y : Three A.X) :=
  f (project j (y,k.fillGraph i n y))

include h

theorem graph_integrable :
    IntegrableOn (readOut i j n f) (k.sheet i n) ρ := by
  have hs := h.slice_projection i n (MeasurableSet.univ (α := Ground A))
  rw [Set.preimage_univ,Set.inter_univ] at hs
  exact hs.integrable_comp_of_integrable (lift_local (h.section_finite i n MeasurableSet.univ)
    (h.preserves j) f)

theorem test {S : Set (Ground A)} (hS : MeasurableSet S) :
    (∫ y in k.sheet i n ∩ input i ⁻¹' S, readOut i i n (h.op i j f) y ∂ρ) =
     ∫ y in k.sheet i n ∩ input i ⁻¹' S, readOut i j n f y ∂ρ := by
  have hs := h.slice_projection i n hS
  have ht := h.section_finite i n hS
  exact (Enumeration.transfer_integral hs (lift_local ht (h.preserves i)
    (h.op i j f)).aestronglyMeasurable).trans
    ((markov_mass (h.preserves i) (h.preserves j) (k.test_meas n hS)
      (k.test_finite _ _) f).trans (Enumeration.transfer_integral hs
        (lift_local ht (h.preserves j) f).aestronglyMeasurable).symm)

theorem input_ae (g : Cross.Space k.ζ) :
    ∀ᵐ y ∂ρ, y ∈ k.sheet i n → g (input i y,k.source i n y) = readOut i i n g y := by
  filter_upwards [h.regular] with y hy hd
  have he := (hy.chosen (i := i) (c := k.source i n y) hd.1.1).2
  change g (input i y,k.source i n y) =
    g (input i y,i.view (k.complete i y (k.source i n y)))
  rw [he]

variable [IsProbabilityMeasure ρ]

theorem project_mean :
    ∀ᵐ y ∂ρ, y ∈ k.sheet i n →
      h.op i j f (input i y,k.source i n y) =
        ∫ z, readOut i j n f z ∂conditional ρ (observed A.closed.1 i) y := by
  have hu := observed A.closed.1 i
  have he := h.input_ae i n (h.op i j f)
  have hs := k.sheet_known i n
  have hm : Measurable[A.U.comap i.view,inferInstance]
      (fun y => h.op i j f (input i y,k.source i n y)) :=
    (Lp.stronglyMeasurable _).measurable.comp
      ((input_base i).prodMk ((k.ground.meas n).comp (input_base i)))
  refine mean_on hu hs hm ?_ (h.graph_integrable i j n f) ?_
  · refine Integrable.congr (h.graph_integrable i i n (h.op i j f)) ?_
    filter_upwards [ae_restrict_of_ae he,ae_restrict_mem (hu _ hs)] with y hy ht
    exact (hy ht).symm
  · rintro _ ⟨B,hB,rfl⟩
    have hb : MeasurableSet (Ground.point ⁻¹' B : Set (Ground A)) := Ground.base_meas hB
    refine Eq.trans ?_ (h.test i j n f hb)
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae he,
      ae_restrict_mem ((hu _ hs).inter ((view_meas i) (A.closed.1 _ hB)))] with y hy ht
    exact hy ht.1

end CompatibleLaw
end Kind
end Pythagorean.Codes

