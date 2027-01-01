import Pythagorean.CrossIntegrated

/-!
# From a joint eigenvector to a single line of adjoint images

Only one coordinate of a product test has to be expanded in the
joint eigenvectors. No simultaneous measurable choice of their
eigenvalues is needed here.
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

open scoped ComplexConjugate

theorem FixedSquare.positive [IsProbabilityMeasure μ] (h : FixedSquare μ F) {u : A} (hu : u ≠ 0) :
    ∃ t : ℝ, 0 < t ∧ ∀ᵐ i ∂μ, ‖((F i)†) u‖ = t := by
  obtain ⟨P,hP,h0⟩ := h
  obtain ⟨i,hi⟩ := hP.exists
  have hn : ((F i)†) u ≠ 0 := by
    intro hz
    apply hu
    apply h0
    rw [← hi,rel_apply,hz,map_zero]
  refine ⟨_,norm_pos_iff.mpr hn,?_⟩
  filter_upwards [hP] with j hj
  have he : F j (((F j)†) u) = F i (((F i)†) u) := DFunLike.congr_fun (hj.trans hi.symm) u
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ),norm_eq_sqrt_re_inner (𝕜 := ℂ) (((F i)†) u),
    adjoint_inner_right,he,adjoint_inner_right]

theorem FixedSquare.injective (h : FixedSquare μ (rev F)) :
    ∀ᵐ i ∂μ, Function.Injective (F i) := by
  obtain ⟨P,hP,h0⟩ := h
  filter_upwards [hP] with i hi u v huv
  apply sub_eq_zero.mp
  apply h0
  rw [← hi,rel_apply,rev,adjoint_adjoint,map_sub,huv,sub_self,map_zero]

variable [SecondCountableTopology A] [SecondCountableTopology B]
  (a : Expansion μ F) {u : A}

theorem Expansion.point (hu : Common a.operators u) :
    ∀ᵐ y ∂μ, ∀ᵐ x ∂μ, ∃ z : ℂ, rel (F x) (F y) u = z • u := by
  let L := ℂ ∙ u
  let W := ⨅ i, L.comap (a.block i).toLinearMap
  have hc : IsClosed (W : Set B) := by
    have he : (W : Set B) = ⋂ i, (a.block i) ⁻¹' (L : Set A) := by
      ext v
      simp [W,Submodule.mem_iInf]
    rw [he]
    exact isClosed_iInter fun i => L.closed_of_finiteDimensional.preimage (a.block i).continuous
  letI : CompleteSpace W := hc.completeSpace_coe
  have hh (j) : ((a.block j)†) u ∈ W := by
    refine (Submodule.mem_iInf _).mpr fun i => ?_
    obtain ⟨z,hz⟩ := hu _ ⟨i,j,rfl⟩
    exact Submodule.mem_span_singleton.mpr ⟨z,hz.symm⟩
  filter_upwards [a.pull W u hh] with y hy
  have he (i) : a.block i (((F y)†) u) ∈ L := (Submodule.mem_iInf (fun j => L.comap (a.block j).toLinearMap)).mp hy i
  filter_upwards [a.push L _ he] with x hx
  obtain ⟨z,hz⟩ := Submodule.mem_span_singleton.mp hx
  exact ⟨z,hz.symm⟩

theorem proportional {L : B →L[ℂ] A} (hi : Function.Injective L)
    {v w : B} (hw : w ≠ 0) (hv : ∃ z : ℂ, L v = z • u)
    (hw' : ∃ z : ℂ, L w = z • u) : ∃ z : ℂ, v = z • w := by
  obtain ⟨a,ha⟩ := hv
  obtain ⟨b,hb⟩ := hw'
  have hn : b ≠ 0 := by
    intro he
    rw [he,zero_smul] at hb
    exact hw (hi (by rw [hb,map_zero]))
  refine ⟨a/b,hi ?_⟩
  rw [map_smul,ha,hb,smul_smul,div_mul_cancel₀ _ hn]

theorem Expansion.line [IsProbabilityMeasure μ] (h : FixedSquare μ F)
    (h' : FixedSquare μ (rev F)) (hn : u ≠ 0) (hu : Common a.operators u) :
    ∃ w : B, w ≠ 0 ∧ ∀ᵐ y ∂μ, ∃ z : ℂ, ‖z‖ = 1 ∧ ((F y)†) u = z • w := by
  obtain ⟨t,ht,hp⟩ := h.positive hn
  obtain ⟨i,hi,he⟩ := ((a.point hu).and hp).exists
  let w := ((F i)†) u
  have hw : w ≠ 0 := norm_pos_iff.mp (he.symm ▸ ht)
  refine ⟨w,hw,?_⟩
  filter_upwards [a.point hu,hp] with y hy hq
  obtain ⟨x,hx,h₁,h₂⟩ := (h'.injective.and (hy.and hi)).exists
  obtain ⟨z,hz⟩ := proportional hx hw h₁ h₂
  refine ⟨z,?_,hz⟩
  have hh : ‖((F y)†) u‖ = ‖z • w‖ := congrArg norm hz
  rw [norm_smul,hq,show ‖w‖ = t from he] at hh
  exact mul_right_cancel₀ ht.ne' (by rw [one_mul,← hh])

end Pythagorean.Cross

