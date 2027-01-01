import Pythagorean.TransitionChange
import Pythagorean.TransitionRigidity

/-!
# The component identity on a type

Weighted first-to-second transition M and every component transition
K satisfy M = K* M K. Reversing the two positions gives M = K M K*.
Consequently values of M f transfer exactly along matches.
-/

noncomputable section

namespace Pythagorean.Codes

open Components Cross MeasureTheory ProbabilityTheory Filter Sating Successive TopologicalSpace
open scoped ENNReal

variable {A : System} {P : Ultrafilter Five}

variable [Nonempty A.X]

namespace Kind

variable (k : Kind A P)


open ContinuousLinearMap
open scoped InnerProductSpace InnerProduct

variable (hs : Cube.Structure) (hp : (P : Filter Five) ≤ five) (hc : A.Sated P)

abbrev M := (k.weighted_compatible hs hp hc).op .first .second

variable {d : Three A.X} (h : Good A P d) (b : k.CompatibleLaw (column A P d))
  (hq : ∀ᵐ w ∂h.matrixLaw, k.Square w)

theorem coefficient_row (i : Position) (u v : Cross.Space k.ζ) :
    ⟪u,k.M hs hp hc v⟫_ℂ =
      ∫ p, k.initial i u v p ∂(k.rowEntries i).lift (k.matrixScale h) := by
  have hw := k.weighted_compatible hs hp hc
  exact (markov_coefficient (hw.preserves .first) (hw.preserves .second) u v).trans
    (Enumeration.transfer_integral (k.project_row h hs hp hc i)
      (coeff_integrable (hw.preserves .first) (hw.preserves .second) u v).aestronglyMeasurable).symm

include h hq

theorem component_identity (i j : Position) (v : Cross.Space k.ζ) :
    k.M hs hp hc v = ((b.op i j)†) (k.M hs hp hc (b.op i j v)) := by
  apply ext_inner_left ℂ
  intro u
  rw [adjoint_inner_right,k.coefficient_row hs hp hc h j,k.coefficient_row hs hp hc h i]
  have hw := k.weighted_compatible hs hp hc
  have hi : Integrable (k.initial j u v) ((k.rowEntries j).lift (k.matrixScale h)) :=
    (k.project_row h hs hp hc j).integrable_comp_of_integrable
      (coeff_integrable (hw.preserves .first) (hw.preserves .second) u v)
  exact (Enumeration.transfer_integral (k.change_rows h hq i j) hi.aestronglyMeasurable).symm.trans
    (k.row_conditional h i hs hp hc hq b j u v)

theorem conserves (i j : Position) : Conserves (k.M hs hp hc) (b.op i j) := by
  have he : (b.op i j)† = b.op j i := markov_adjoint _ _
  have hh : (b.op j i)† = b.op i j := markov_adjoint _ _
  refine ⟨markov_bound _ _,markov_bound _ _,?_,k.component_identity hs hp hc h b hq i j,?_⟩
  · rw [he]
    exact markov_bound _ _
  intro v
  rw [he,← hh]
  exact k.component_identity hs hp hc h b hq j i v

theorem exact_transition (i j : Position) (f : Cross.Space k.ζ) :
    ∀ᵐ p ∂k.tuples.lift (column A P d),
      k.M hs hp hc f (project j p) = k.M hs hp hc (b.op i j f) (project i p) := by
  have ht := k.conserves hs hp hc h b hq i j
  rw [← ht.commutes f]
  filter_upwards [markov_exact (b.preserves i) (b.preserves j) (ht.isometric f)] with p hp
  exact hp.symm

end Kind
end Pythagorean.Codes

