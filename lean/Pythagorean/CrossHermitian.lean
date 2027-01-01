import Pythagorean.CrossSpectrum

/-!
# Common eigenvectors of a commuting family closed under adjoints

For each operator L we include both L + L* and iL - iL* in a
self-adjoint family. This avoids any normality or spectral
hypothesis on a pointwise conditional operator.
-/

noncomputable section

namespace Pythagorean.Cross

open ContinuousLinearMap
open scoped InnerProductSpace InnerProduct ComplexConjugate

variable {A : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A] [CompleteSpace A]
  {D : Set (A →L[ℂ] A)} {L M : A →L[ℂ] A}

def part (L : A →L[ℂ] A) (z : ℂ) := z • L + (conj z) • (L†)

theorem part_symmetric (L : A →L[ℂ] A) (z : ℂ) : (part L z).IsSymmetric := by
  intro u v
  change ⟪part L z u,v⟫_ℂ = ⟪u,part L z v⟫_ℂ
  simp only [part,add_apply,smul_apply,inner_add_left,inner_add_right,inner_smul_left,
    inner_smul_right,adjoint_inner_left,adjoint_inner_right,starRingEnd_apply,star_star]
  rw [add_comm]

theorem scaled (h : Commute L M) (a b : ℂ) : Commute (a • L) (b • M) := by
  show a • L * b • M = b • M * a • L
  rw [smul_mul_assoc,mul_smul_comm,h.eq,smul_mul_assoc,mul_smul_comm,smul_comm]

theorem restore (L : A →L[ℂ] A) (v : A) :
    L v = (1/2 : ℂ) • (part L 1 v - Complex.I • part L Complex.I v) := by
  simp only [part,add_apply,smul_apply,map_one,one_smul,Complex.conj_I]
  rw [smul_add,smul_smul,smul_smul,Complex.I_mul_I,mul_neg,Complex.I_mul_I]
  module

def Common (D : Set (A →L[ℂ] A)) (v : A) : Prop :=
  ∀ L ∈ D, ∃ z : ℂ, L v = z • v

theorem commuting_total (hs : ∀ L ∈ D, L† ∈ D)
    (hc : ∀ L ∈ D, ∀ M ∈ D, Commute L M) (hk : ∀ L ∈ D, IsCompactOperator L)
    (h0 : ∀ w, (∀ L ∈ D, L w = 0) → w = 0)
    {v : A} (hv : ∀ u, Common D u → ⟪v,u⟫_ℂ = 0) : v = 0 := by
  let T : D × ℂ → A →L[ℂ] A := fun i => part i.1.val i.2
  have he (i j : D × ℂ) : Commute (T i) (T j) := by
    have h := i.1.property
    have g := j.1.property
    exact ((scaled (hc _ h _ g) _ _).add_right (scaled (hc _ h _ (hs _ g)) _ _)).add_left
      ((scaled (hc _ (hs _ h) _ g) _ _).add_right (scaled (hc _ (hs _ h) _ (hs _ g)) _ _))
  have ht (i : D × ℂ) : IsCompactOperator (T i) :=
    ((hk _ i.1.property).smul i.2).add ((hk _ (hs _ i.1.property)).smul (conj i.2))
  refine joint_total (T := T) (fun i => part_symmetric _ _) he ht ?_ ?_
  · intro u hu
    apply hv
    intro L hl
    obtain ⟨a,ha⟩ := hu (⟨L,hl⟩,1)
    obtain ⟨b,hb⟩ := hu (⟨L,hl⟩,Complex.I)
    change part L 1 u = a • u at ha
    change part L Complex.I u = b • u at hb
    refine ⟨(1/2) * (a - Complex.I * b),?_⟩
    rw [restore L u,ha,hb]
    module
  intro w hw
  apply h0
  intro L hl
  have ha : part L 1 w = 0 := hw (⟨L,hl⟩,1)
  have hb : part L Complex.I w = 0 := hw (⟨L,hl⟩,Complex.I)
  rw [restore L w,ha,hb,smul_zero,sub_zero,smul_zero]

end Pythagorean.Cross

