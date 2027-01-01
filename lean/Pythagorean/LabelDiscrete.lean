import Pythagorean.LabelOrbit
import Pythagorean.TransitionGeometry

/-!
# Discreteness of the multiset of vectors away from zero

Tests from a countable dense family have square-summable scalar
products on each typical fibre. Every nonzero vector has a
neighbourhood detected by one of the tests.
-/

noncomputable section

namespace Pythagorean.Cross

open MeasureTheory Set TopologicalSpace Filter Metric
open scoped ENNReal InnerProductSpace InnerProduct

variable {H I : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [SecondCountableTopology H]

def Sparse {V : Type} [MetricSpace V] [Zero V] (u : I → V) :=
  (∀ i, u i ≠ 0) ∧ ∀ v : V, v ≠ 0 → ∃ ε > 0, {i | dist (u i) v < ε}.Finite

theorem finite_near (u : I → H)
    (h : ∀ n, (∑' i, ENNReal.ofReal (‖⟪u i,denseSeq H n⟫_ℂ‖ ^ 2)) ≠ ∞)
    (v : H) (hv : v ≠ 0) : ∃ ε > 0, {i | dist (u i) v < ε}.Finite := by
  obtain ⟨n,hn⟩ : ∃ n, ⟪v,denseSeq H n⟫_ℂ ≠ 0 := by
    by_contra! h₀
    apply hv
    exact eq_of_dense_inner fun n => by rw [h₀ n,inner_zero_left]
  let N (x : H) := ‖⟪x,denseSeq H n⟫_ℂ‖ ^ 2
  have hc : Continuous N := (continuous_id.inner continuous_const).norm.pow 2
  have hm : 0 < N v := pow_pos (norm_pos_iff.mpr hn) _
  have ho := (isOpen_lt continuous_const hc).mem_nhds (x := v) (half_lt_self hm)
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp ho
  refine ⟨ε,hε,(ENNReal.finite_const_le_of_tsum_ne_top (h n)
    (ENNReal.ofReal_pos.mpr (half_pos hm)).ne').subset ?_⟩
  intro i hi
  exact ENNReal.ofReal_le_ofReal (show N v / 2 < N (u i) from he hi).le

end Pythagorean.Cross

namespace Pythagorean.Codes

open Components Cross MeasureTheory ProbabilityTheory Filter Sating Successive TopologicalSpace
open scoped ENNReal

variable {A : System} {P : Ultrafilter Five}

variable [Nonempty A.X]

namespace Kind

variable (k : Kind A P)


open scoped InnerProductSpace InnerProduct

abbrev Labels (x : A.X) := {c : Name // k.present x c}

theorem fibre_l2 (f : k.V) : ∀ᵐ x ∂A.μ,
    (∑' c : k.Labels x, ENNReal.ofReal (‖f (⟨x⟩,c.val)‖ ^ 2)) ≠ ∞ := by
  let g (w : Space A) := ENNReal.ofReal (‖f w‖ ^ 2)
  have hm : Measurable g := (((Lp.stronglyMeasurable f).measurable.norm).pow_const 2).ennreal_ofReal
  have ht : (∫⁻ w, g w ∂k.ζ) ≠ ∞ := by
    have hi := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).mp (Lp.memLp f)
    unfold g
    rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ => sq_nonneg _)]
    exact ENNReal.ofReal_ne_top
  let p := Prod.map (Ground.mk (A := A)) (id (α := Name))
  have hp : Measurable p := k.ground_preserving.measurable
  have hh : (∫⁻ w, g w ∂k.ζ) = ∫⁻ x, k.lines.fibreSum (g ∘ p) x ∂A.μ := by
    rw [← k.ground_preserving.map_eq,lintegral_map hm hp,← k.lines.lintegral_lift (hm.comp hp)]
    rfl
  rw [hh] at ht
  filter_upwards [ae_lt_top (k.lines.over_meas (hm.comp hp)) ht,k.line_cover] with x hx hh
  rw [Enumeration.over_eq hh] at hx
  exact hx.ne

def attached (ψ : Space A → k.V) (x : A.X) (c : k.Labels x) := ψ (⟨x⟩,c.val)

theorem discrete {M : k.V →L[ℂ] k.V} {ψ : Space A → k.V} (r : Represents k.ζ M ψ) :
    ∀ᵐ x ∂A.μ, Sparse (k.attached ψ x) := by
  letI := k.separable
  let v := denseSeq k.V
  filter_upwards [k.on_labels r.nz,ae_all_iff.mpr fun n => k.fibre_l2 (M (v n)),
    ae_all_iff.mpr fun n => k.on_labels (r.eval (v n))] with x hx hh hv
  refine ⟨fun i => hx _ i.property,finite_near _ ?_⟩
  intro n
  have he (i : k.Labels x) : ⟪k.attached ψ x i,denseSeq k.V n⟫_ℂ =
      M (v n) (⟨x⟩,i.val) := hv n _ i.property
  simp_rw [he]
  exact hh n

end Kind
end Pythagorean.Codes

