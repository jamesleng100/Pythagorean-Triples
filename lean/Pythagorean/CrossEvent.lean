import Pythagorean.CrossProjection
import Pythagorean.CrossAverages
import Pythagorean.LinePhase

/-!
# Event tests and phase vectors in complex L²
-/

noncomputable section

namespace Pythagorean.Cross

open MeasureTheory Filter Set TopologicalSpace ContinuousLinearMap Lines
open scoped InnerProductSpace InnerProduct ComplexConjugate

variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

open scoped ENNReal

scoped instance twoFinite : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩

theorem detect {u v : Space μ}
    (h : ∀ R : Events X, ⟪event μ R.property,u⟫_ℂ = ⟪event μ R.property,v⟫_ℂ) : u = v := by
  have hi := (Lp.memLp (u-v)).integrable fact_one_le_two_ennreal.elim
  apply sub_eq_zero.mp
  apply Lp.ext
  refine EventuallyEq.trans ?_ (Lp.coeFn_zero ℂ 2 μ).symm
  apply hi.ae_eq_zero_of_forall_setIntegral_eq_zero
  intro S hs _
  rw [← event_integral hs,inner_sub_right,sub_eq_zero]
  exact h ⟨S,hs⟩

theorem circ_mem (μ : Measure X) [IsProbabilityMeasure μ] {χ : X → Circle}
    (hχ : Measurable χ) : MemLp (fun x => (χ x:ℂ)) 2 μ :=
  MemLp.of_bound ((show Continuous (fun z : Circle => (z : ℂ)) from
    continuous_subtype_val).measurable.comp hχ).aestronglyMeasurable 1
    (Eventually.of_forall fun x => (Circle.norm_coe (χ x)).le)

def circ (μ : Measure X) [IsProbabilityMeasure μ] {χ : X → Circle} (hχ : Measurable χ) :
    Space μ := (circ_mem μ hχ).toLp _

theorem circ_apply {χ : X → Circle} (hχ : Measurable χ) :
    ⇑(circ μ hχ) =ᵐ[μ] fun x => (χ x:ℂ) := (circ_mem μ hχ).coeFn_toLp

variable {A B : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A] [CompleteSpace A]
  [NormedAddCommGroup B] [InnerProductSpace ℂ B] [CompleteSpace B] {F : X → B →L[ℂ] A}

theorem Expansion.block_zero_iff (d : Expansion μ F) [SecondCountableTopology B] (u : A) :
    (∀ R, ((d.block R)†) u = 0) ↔ u ∈ silent μ F := by
  constructor
  · intro h
    have hh (v : B) : ∀ᵐ x ∂μ, ⟪u,F x v⟫_ℂ = 0 := by
      apply d.zero
      intro i
      rw [← adjoint_inner_left,h i,inner_zero_left]
    have hc (x : X) : IsClosed {v | ⟪u,F x v⟫_ℂ = 0} :=
      isClosed_eq (continuous_const.inner ((F x).continuous)) continuous_const
    change ∀ᵐ x ∂μ, ((F x)†) u = 0
    filter_upwards [simultaneous (V := ⊤) hc (fun v _ => hh v)] with x hx
    apply (inner_self_eq_zero (𝕜 := ℂ)).mp
    rw [adjoint_inner_left]
    exact hx _ (by trivial)
  intro h i
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  rw [adjoint_inner_left,d.mean]
  apply integral_eq_zero_of_ae
  change ∀ᵐ x ∂μ, ((F x)†) u = 0 at h
  filter_upwards [ae_restrict_of_ae h] with x hx
  rw [← adjoint_inner_left,hx,inner_zero_left,Pi.zero_apply]

theorem simultaneous_on [SecondCountableTopology A] {V : Set A} {p : X → A → Prop}
    (hc : ∀ x, IsClosed {v | p x v}) (h : ∀ v ∈ V, ∀ᵐ x ∂μ, p x v) :
    ∀ᵐ x ∂μ, ∀ v ∈ V, p x v := by
  rcases V.eq_empty_or_nonempty with he|he
  · simp [he]
  letI : Nonempty V := he.to_subtype
  filter_upwards [ae_all_iff.mpr fun i => h _ (denseSeq V i).property] with x hx v hv
  have hs : Set.range (denseSeq V) ⊆ {w : V | p x w} := by
    rintro _ ⟨i,rfl⟩
    exact hx i
  exact closure_minimal hs ((hc x).preimage continuous_subtype_val) (denseRange_denseSeq V ⟨v,hv⟩)

end Pythagorean.Cross

