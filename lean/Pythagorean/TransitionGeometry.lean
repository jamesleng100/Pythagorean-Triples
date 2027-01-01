import Pythagorean.TransitionIdentity
import Pythagorean.TransitionRepresent
import Pythagorean.CountingBound

/-!
# The representing vectors for a single membership type

The component operators in both directions move all the countably
many matched vectors simultaneously, for almost every triple.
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

abbrev V := Cross.Space k.ζ

theorem separable : SecondCountableTopology k.V := by
  letI : Fact ((2:ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  exact (Lp.compMeasurePreservingₗᵢ ℂ _ k.ground_preserving).isometry.isEmbedding.secondCountableTopology

variable (hs : Cube.Structure) (hp : (P : Filter Five) ≤ five) (hc : A.Sated P)

theorem vectors : ∃ ψ, Represents k.ζ (k.M hs hp hc) ψ := by
  letI := k.separable
  have hw := k.weighted_compatible hs hp hc
  have hd : Density (k.tuples.lift k.weighted) k.ζ (project .first) (project .second) k.weight⁻¹ :=
    ⟨hw.preserves .first,hw.preserves .second,ENNReal.inv_ne_top.mpr (k.weight_pos hs hp hc).ne',
      k.pair_dominated hs hp hc⟩
  exact hd.exists_representation

variable {d : Three A.X} (h : Good A P d) (b : k.CompatibleLaw (column A P d))
  (hq : ∀ᵐ w ∂h.matrixLaw, k.Square w) {ψ : Space A → k.V}
  (r : Represents k.ζ (k.M hs hp hc) ψ)

include h hq r

theorem component_motion (i j : Position) :
    ∀ᵐ w ∂k.tuples.lift (column A P d), ψ (project j w) = b.op j i (ψ (project i w)) := by
  letI := k.separable
  have he := r.motion (b.preserves i) (b.preserves j) (b.op i j)
    (k.exact_transition hs hp hc h b hq i j)
  rwa [show (b.op i j)† = b.op j i from markov_adjoint _ _] at he

theorem component_operators (i j : Position) :
    ∀ᵐ y ∂column A P d, ∀ t, k.matched y t →
      ψ (project j (y,t)) = b.op j i (ψ (project i (y,t))) := by
  have h₀ := k.component_motion hs hp hc h b hq r i j
  rw [Enumeration.lift,Measure.ae_sum_iff] at h₀
  let Q (y : Three A.X) (t : Tuple) : Prop :=
    ψ (project j (y,t)) = b.op j i (ψ (project i (y,t)))
  have hv (n : ℕ) : ∀ᵐ y ∂column A P d, y ∈ k.tuples.domain n → Q y (k.tuples.read n y) := by
    refine (ae_restrict_iff' (k.tuples.domain_meas n)).mp ?_
    have hg : MeasurePreserving (k.tuples.graph n)
        ((column A P d).restrict (k.tuples.domain n))
        (((column A P d).restrict (k.tuples.domain n)).map (k.tuples.graph n)) :=
      ⟨k.tuples.graph_meas n,rfl⟩
    exact hg.quasiMeasurePreserving.ae (h₀ n)
  filter_upwards [b.regular,ae_all_iff.mpr hv] with y hy hh t ht
  obtain ⟨n,hn,h'⟩ := k.tuples.fresh_cover hy.complete ht
  rw [← h']
  exact hh n hn

end Kind
end Pythagorean.Codes

