import Pythagorean.CrossActive

/-!
# Compact averages of a weakly integrable family of operators

All integration takes place in scalar coefficients. Pointwise
identities linear in a single operator pass to its average, and
closed linear constraints on every set integral pass back to
almost every point.
-/

noncomputable section

namespace Pythagorean.Cross

open MeasureTheory Filter Set TopologicalSpace ContinuousLinearMap
open scoped InnerProductSpace InnerProduct

variable {A B E H : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A] [CompleteSpace A]
  [NormedAddCommGroup B] [InnerProductSpace ℂ B] [CompleteSpace B]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

open scoped ComplexConjugate

variable {X : Type} [MeasurableSpace X] {μ : Measure X}
  {F : X → B →L[ℂ] A} {L : B →L[ℂ] A} {S : Set X}

def Mean (μ : Measure X) (F : X → B →L[ℂ] A) (S : Set X) (L : B →L[ℂ] A) : Prop :=
  ∀ u v, ⟪u,L v⟫_ℂ = ∫ x in S, ⟪u,F x v⟫_ℂ ∂μ

theorem Mean.reversed (h : Mean μ F S L) :
    Mean μ (fun x => (F x)†) S (L†) := by
  intro v u
  simp only [adjoint_inner_right]
  rw [← inner_conj_symm,h,← integral_conj]
  simp only [inner_conj_symm]

theorem Mean.substitute (h : Mean μ F S L) (M N : A →L[ℂ] E) (U V : H →L[ℂ] B)
    (he : ∀ᵐ x ∂μ, ∀ v, M (F x (U v)) = N (F x (V v))) (v : H) :
    M (L (U v)) = N (L (V v)) := by
  have hh (w : E) : ⟪w,M (L (U v))⟫_ℂ = ⟪w,N (L (V v))⟫_ℂ := by
    rw [← adjoint_inner_left,← adjoint_inner_left N,h,h]
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae he] with x hx
    rw [adjoint_inner_left,adjoint_inner_left,hx]
  apply sub_eq_zero.mp
  refine (inner_self_eq_zero (𝕜 := ℂ)).mp ?_
  rw [inner_sub_right,hh,sub_self]

abbrev Events (X : Type) [MeasurableSpace X] := {S : Set X // MeasurableSet S}

structure Expansion (μ : Measure X) (F : X → B →L[ℂ] A) where
  block : Events X → B →L[ℂ] A
  compact : ∀ i, IsCompactOperator (block i)
  mean : ∀ i, Mean μ F i.val (block i)
  integrable : ∀ u v, Integrable (fun x => ⟪u,F x v⟫_ℂ) μ

namespace Expansion

variable (d : Expansion μ F)

theorem zero {u : A} {v : B} (h : ∀ i, ⟪u,d.block i v⟫_ℂ = 0) :
    ∀ᵐ x ∂μ, ⟪u,F x v⟫_ℂ = 0 := by
  apply (d.integrable u v).ae_eq_zero_of_forall_setIntegral_eq_zero
  intro S hS _
  exact ((d.mean ⟨S,hS⟩) u v).symm.trans (h _)

theorem push [SecondCountableTopology A] (W : Submodule ℂ A) [W.HasOrthogonalProjection]
    (v : B) (h : ∀ i, d.block i v ∈ W) : ∀ᵐ x ∂μ, F x v ∈ W := by
  have hh (u : A) (hu : u ∈ Wᗮ) : ∀ᵐ x ∂μ, ⟪u,F x v⟫_ℂ = 0 :=
    d.zero fun i => (W.mem_orthogonal' _).mp hu _ (h i)
  have hc (x : X) : IsClosed {u | ⟪u,F x v⟫_ℂ = 0} :=
    isClosed_eq (continuous_id.inner continuous_const) continuous_const
  filter_upwards [simultaneous hc hh] with x hx
  rw [← W.orthogonal_orthogonal]
  exact ((Wᗮ).mem_orthogonal _).mpr hx

theorem pull [SecondCountableTopology B] (W : Submodule ℂ B) [W.HasOrthogonalProjection]
    (u : A) (h : ∀ i, ((d.block i)†) u ∈ W) :
    ∀ᵐ x ∂μ, ((F x)†) u ∈ W := by
  have hh (v : B) (hv : v ∈ Wᗮ) : ∀ᵐ x ∂μ, ⟪u,F x v⟫_ℂ = 0 := by
    apply d.zero
    intro i
    rw [← adjoint_inner_left]
    exact (W.mem_orthogonal _).mp hv _ (h i)
  have hc (x : X) : IsClosed {v | ⟪u,F x v⟫_ℂ = 0} :=
    isClosed_eq (continuous_const.inner ((F x).continuous)) continuous_const
  filter_upwards [simultaneous hc hh] with x hx
  rw [← W.orthogonal_orthogonal]
  refine ((Wᗮ).mem_orthogonal' _).mpr fun v hv => ?_
  rw [adjoint_inner_left]
  exact hx v hv

end Expansion
end Pythagorean.Cross

