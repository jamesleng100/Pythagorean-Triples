import Pythagorean.CrossMaps

/-!
# Constancy and injectivity of the positive squares

First compare the unrestricted operators on the active space of
the transverse edge. The resulting assertion applies to any reducing
subspaces inside the appropriate intersections.
-/

noncomputable section

namespace Pythagorean.Cross

open MeasureTheory Filter Set TopologicalSpace ContinuousLinearMap
open scoped InnerProductSpace InnerProduct

variable {A B E H : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A] [CompleteSpace A]
  [NormedAddCommGroup B] [InnerProductSpace ℂ B] [CompleteSpace B]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable {X : Type} [MeasurableSpace X]
  {μ ν κ ρ : Measure X} {F : X → B →L[ℂ] A} {G : X → H →L[ℂ] E}
  {K : X → E →L[ℂ] A} {N : X → H →L[ℂ] B}

open Components

def FixedSquare (μ : Measure X) (F : X → B →L[ℂ] A) : Prop :=
  ∃ P : A →L[ℂ] A, (∀ᵐ x ∂μ, rel (F x) (F x) = P) ∧ ∀ v, P v = 0 → v = 0

theorem positive_zero {L : B →L[ℂ] A} {v : A} (h : rel L L v = 0) : (L†) v = 0 := by
  refine (inner_self_eq_zero (𝕜 := ℂ)).mp ?_
  rw [adjoint_inner_right,show L ((L†) v) = 0 from h,inner_zero_left]

variable [SecondCountableTopology A]

variable {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [StandardBorelSpace X]
  {σ : Measure Ω} [IsProbabilityMeasure σ] [IsProbabilityMeasure μ]
  [IsProbabilityMeasure ν] [IsProbabilityMeasure κ] [IsProbabilityMeasure ρ]
  {x y c d : Ω → X}

theorem square_agree (hp : MeasurePreserving (fun t => (x t,(c t,y t))) σ
      (μ.prod (κ.prod ν)))
    (h : ∀ᵐ t ∂σ, Tile (F (x t)) (G (y t)) (K (c t)) (N (d t))) :
    ∃ u, ∀ᵐ i ∂μ, ∀ v ∈ active κ K, rel (F i) (F i) v = rel (F u) (F u) v := by
  have he : ∀ᵐ p ∂μ.prod (κ.prod ν), ∀ v,
      rel (F p.1) (F p.1) (K p.2.1 v) = K p.2.1 (rel (G p.2.2) (G p.2.2) v) :=
    transfer_ae hp (h.mono fun _ ht => ht.square)
  have hh := Measure.ae_ae_of_ae_prod he
  obtain ⟨u,hu⟩ := hh.exists
  refine ⟨u,?_⟩
  filter_upwards [hh] with i hi
  apply agree_active
  filter_upwards [Measure.ae_ae_of_ae_prod (hi.and hu)] with j hj
  obtain ⟨_,h₁,h₂⟩ := hj.exists
  exact fun v => (h₁ v).trans (h₂ v).symm

theorem compress_fixed {V : Submodule ℂ B} {W : Submodule ℂ A}
    [CompleteSpace V] [CompleteSpace W]
    (hw : W ≤ active μ F) (hw' : W ≤ active κ K)
    (hr : ∀ᵐ i ∂μ, Reduces V W (F i))
    (hp : MeasurePreserving (fun t => (x t,(c t,y t))) σ (μ.prod (κ.prod ν)))
    (h : ∀ᵐ t ∂σ, Tile (F (x t)) (G (y t)) (K (c t)) (N (d t))) :
    FixedSquare μ (fun i => compress V W (F i)) := by
  obtain ⟨u,hu⟩ := square_agree hp h
  let P := compress W W (rel (F u) (F u))
  have he : ∀ᵐ i ∂μ, rel (compress V W (F i)) (compress V W (F i)) = P := by
    filter_upwards [hr,hu] with i hi hh
    apply ContinuousLinearMap.ext
    intro v
    change _ = W.orthogonalProjectionOnto (rel (F u) (F u) v)
    rw [← hh v (hw' v.property)]
    apply Subtype.ext
    rw [rel_apply,compress_adjoint,hi.compress_apply,hi.adjoint.compress_apply]
    exact (W.starProjection_eq_self_iff.mpr
      (hi.forward _ (hi.backward _ v.property))).symm
  refine ⟨P,he,?_⟩
  intro v hv
  have hs : (v : A) ∈ silent μ F := by
    change ∀ᵐ i ∂μ, ((F i)†) v = 0
    filter_upwards [he,hr] with i h₁ h₂
    have hz := positive_zero ((DFunLike.congr_fun h₁ v).trans hv)
    rw [compress_adjoint] at hz
    rw [← h₂.adjoint.compress_apply,hz]
    rfl
  apply Subtype.ext
  exact inner_self_eq_zero.mp ((Submodule.mem_orthogonal _ _).mp (hw v.property) _ hs)

end Pythagorean.Cross

