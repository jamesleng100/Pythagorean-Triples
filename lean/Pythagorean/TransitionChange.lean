import Pythagorean.TransitionPair

/-!
# Pass a conditional identity to the two counting integrals
-/

noncomputable section

namespace Pythagorean.Codes

open Components Cross MeasureTheory ProbabilityTheory Filter Sating Successive TopologicalSpace
open scoped ENNReal

variable {A : System} {P : Ultrafilter Five}

variable [Nonempty A.X]

namespace Kind

variable (k : Kind A P)


variable {d : Three A.X} (h : Good A P d) (i : Position)

theorem compare_lifts (hw : k.weight ≠ 0)
    {f g : Three (Three A.X) × Tuple → ℂ}
    (hf : Integrable f ((k.rowEntries i).lift (k.matrixScale h)))
    (hg : Integrable g ((k.rowEntries i).lift (k.matrixScale h)))
    (he : ∀ᵐ w ∂h.matrixLaw, ∀ t, k.matched (row i w) t →
      (∫ z, f (z,t) ∂conditional h.matrixLaw (rowBase_le A P i) w) = g (w,t)) :
    (∫ p, f p ∂(k.rowEntries i).lift (k.matrixScale h)) =
      ∫ p, g p ∂(k.rowEntries i).lift (k.matrixScale h) := by
  refine (k.rowEntries i).integrate_sections (k.row_full h i) hf hg ?_
  intro n
  have ht := (k.rowEntries i).front_preserving (k.row_full h i) n
  have hi := ht.integrable_comp_of_integrable hf.integrableOn
  have hw' : k.weight ≠ ∞ := measure_ne_top _ _
  have hh := hi.smul_measure hw'
  rw [matrixScale,Measure.restrict_smul,smul_smul,ENNReal.mul_inv_cancel hw hw',one_smul] at hh
  rw [matrixScale,Measure.restrict_smul,integral_smul_measure,integral_smul_measure]
  congr 1
  refine (integral_on (rowBase_le A P i) (k.row_event i n) hh).trans ?_
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae he,ae_restrict_mem ((k.rowEntries i).domain_meas n),
    ae_restrict_of_ae (known (μ := h.matrixLaw) (rowBase_le A P i) (k.row_label i n))]
    with w hw ht hk
  refine Eq.trans ?_ (hw _ ht.1)
  apply integral_congr_ae
  filter_upwards [hk] with z hz
  change f (z,(k.rowEntries i).read n z) = _
  rw [hz]

theorem row_conditional (hs : Cube.Structure) (hp : (P : Filter Five) ≤ five) (hc : A.Sated P)
    (hq : ∀ᵐ w ∂h.matrixLaw, k.Square w) (b : k.CompatibleLaw (column A P d))
    (j : Position) (u v : Cross.Space k.ζ) :
    (∫ p, k.transported i j u v p ∂(k.rowEntries i).lift (k.matrixScale h)) =
      ∫ p, k.initial i (b.op i j u) (b.op i j v) p ∂(k.rowEntries i).lift (k.matrixScale h) := by
  have hm := k.weighted_compatible hs hp hc
  have hi (l : Position) (u v : Cross.Space k.ζ) :
      Integrable (k.initial l u v) ((k.rowEntries l).lift (k.matrixScale h)) :=
    (k.project_row h hs hp hc l).integrable_comp_of_integrable
      (coeff_integrable (hm.preserves .first) (hm.preserves .second) u v)
  exact k.compare_lifts h i (k.weight_pos hs hp hc).ne'
    ((k.change_rows h hq i j).integrable_comp_of_integrable (hi j u v)) (hi i _ _)
    (k.row_average h b i j u v hs hp hc hq)

end Kind
end Pythagorean.Codes

