import Mathlib

/-!
# Simultaneous eigenvectors of commuting compact self-adjoint operators

Apply the finite-dimensional joint eigenspace theorem separately
on each nonzero eigenspace of each operator. We need only totality
of the joint eigenvectors, without a choice of orthonormal basis.
-/

noncomputable section

namespace Pythagorean.Cross

open Module Module.End Filter ContinuousLinearMap
open scoped InnerProductSpace

variable {A I : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A] [CompleteSpace A]

def JointVector (T : I → A →L[ℂ] A) (v : A) : Prop := ∀ i, ∃ z : ℂ, T i v = z • v

variable {T : I → A →L[ℂ] A} (hs : ∀ i, (T i).IsSymmetric)
  (hc : ∀ i j, Commute (T i) (T j)) (hk : ∀ i, IsCompactOperator (T i))
  {v : A} (hv : ∀ u, JointVector T u → ⟪v,u⟫_ℂ = 0)

include hs hc hk hv

theorem finite_slice (i : I) {z : ℂ} (hz : z ≠ 0) {u : A}
    (hu : u ∈ eigenspace (T i).toLinearMap z) : ⟪v,u⟫_ℂ = 0 := by
  let W := eigenspace (T i).toLinearMap z
  letI : FiniteDimensional ℂ W := ContinuousLinearMap.finite_dimensional_eigenspace (hk i) z hz
  have hinv (j : I) (w : A) (hw : w ∈ W) : T j w ∈ W := by
    have he : T i w = z • w := mem_eigenspace_iff.mp hw
    apply mem_eigenspace_iff.mpr
    change T i (T j w) = _
    rw [show T i (T j w) = T j (T i w) from DFunLike.congr_fun (hc i j).eq w,he,map_smul]
  let S (j : I) : W →ₗ[ℂ] W := (T j).toLinearMap.restrict (hinv j)
  have hs' (j : I) : (S j).IsSymmetric := (hs j).restrict_invariant (hinv j)
  have hc' (j k : I) : Commute (S j) (S k) := by
    apply LinearMap.ext
    intro w
    apply Subtype.ext
    exact DFunLike.congr_fun (hc j k).eq (w : A)
  let L : W →ₗ[ℂ] ℂ := (innerSL ℂ v).toLinearMap.comp W.subtype
  have htop : ⊤ ≤ LinearMap.ker L := by
    rw [← LinearMap.IsSymmetric.iSup_iInf_eq_top_of_commute hs' (fun j k _ => hc' j k)]
    refine iSup_le fun χ w hw => ?_
    apply LinearMap.mem_ker.mpr
    refine hv (w : A) fun j => ⟨χ j,?_⟩
    have he : S j w = χ j • w := mem_eigenspace_iff.mp ((Submodule.mem_iInf (fun j => eigenspace (S j) (χ j))).mp hw j)
    exact congrArg Subtype.val he
  exact LinearMap.mem_ker.mp (htop (show (⟨u,hu⟩ : W) ∈ (⊤ : Submodule ℂ W) from trivial))

theorem joint_total (h0 : ∀ w, (∀ i, T i w = 0) → w = 0) : v = 0 := by
  apply h0
  intro i
  have h : T i v ∈ (⨆ z, eigenspace (T i).toLinearMap z)ᗮ := by
    rw [← Submodule.iInf_orthogonal]
    refine (Submodule.mem_iInf _).mpr fun z => (Submodule.mem_orthogonal' _ _).mpr fun u hu => ?_
    have he : T i u = z • u := mem_eigenspace_iff.mp hu
    change ⟪T i v,u⟫_ℂ = 0
    rw [show ⟪T i v,u⟫_ℂ = ⟪v,T i u⟫_ℂ from hs i v u,he,inner_smul_right]
    by_cases hz : z = 0
    · rw [hz,zero_mul]
    rw [finite_slice hs hc hk hv i hz hu,mul_zero]
  rw [ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot (hk i) (hs i)] at h
  exact h

end Pythagorean.Cross

