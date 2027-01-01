import Pythagorean.CrossAverages
import Pythagorean.CrossDiagonal
import Pythagorean.CrossHermitian

/-!
# Passing from the relative products to compact operators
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

namespace Expansion

variable (a : Expansion μ F)

theorem commute {M : A →L[ℂ] A}
    (h : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, Commute M (rel (F x) (F y))) (i j : Events X) :
    Commute M (rel (a.block i) (a.block j)) := by
  have he : ∀ᵐ x ∂μ, ∀ v, M (F x (((a.block j)†) v)) = F x (((a.block j)†) (M v)) := by
    filter_upwards [h] with x hx
    exact (a.mean j).reversed.substitute (M ∘L F x) (F x) (ContinuousLinearMap.id ℂ A) M
      (hx.mono fun _ ht v => DFunLike.congr_fun ht.eq v)
  exact ContinuousLinearMap.ext ((a.mean i).substitute M (ContinuousLinearMap.id ℂ A)
    ((a.block j)†) (((a.block j)†) ∘L M) he)

def operators : Set (A →L[ℂ] A) :=
  {M | ∃ i j, M = rel (a.block i) (a.block j)}

theorem compact_member {M} (h : M ∈ a.operators) : IsCompactOperator M := by
  obtain ⟨i,j,rfl⟩ := h
  exact (a.compact i).comp_clm ((a.block j)†)

theorem adjoint_member {M} (h : M ∈ a.operators) : M† ∈ a.operators := by
  obtain ⟨i,j,rfl⟩ := h
  exact ⟨j,i,rel_adjoint _ _⟩

theorem separates [SecondCountableTopology B] [IsProbabilityMeasure μ]
    (hf : FixedSquare μ F) (v : A) (h : ∀ M ∈ a.operators, M v = 0) : v = 0 := by
  obtain ⟨P,hP,h0⟩ := hf
  have hd : ∀ᵐ x ∂μ, ((F x)†) v ∈ (⊥ : Submodule ℂ B) :=
    a.pull _ v fun i => positive_zero (h _ ⟨i,i,rfl⟩)
  obtain ⟨x,hx,he⟩ := (hd.and hP).exists
  apply h0
  rw [← he,rel_apply,show ((F x)†) v = 0 from hx,map_zero]

end Expansion

theorem averaged_commute (a : Expansion μ F) (b : Expansion κ K)
    (h : Products μ κ F K) {M L} (hm : M ∈ a.operators) (hl : L ∈ b.operators) :
    Commute M L := by
  obtain ⟨i,j,rfl⟩ := hm
  obtain ⟨k,l,rfl⟩ := hl
  apply Commute.symm
  refine a.commute ?_ i j
  filter_upwards [h] with x hx
  filter_upwards [hx] with y hy
  exact (b.commute hy k l).symm

theorem integrated_total [SecondCountableTopology B] [IsProbabilityMeasure μ]
    (a : Expansion μ F) (b : Expansion κ K) (h : FourProducts μ κ F K)
    (hf : FixedSquare μ F) {v : A}
    (hv : ∀ u, Common (a.operators ∪ b.operators) u → ⟪v,u⟫_ℂ = 0) : v = 0 := by
  refine commuting_total ?_ ?_ ?_ ?_ hv
  · rintro L (hl|hl)
    · exact Or.inl (a.adjoint_member hl)
    exact Or.inr (b.adjoint_member hl)
  · rintro L (hl|hl) M (hm|hm)
    · exact averaged_commute a a h.rows hl hm
    · exact averaged_commute a b h.across hl hm
    · exact averaged_commute b a h.back hl hm
    exact averaged_commute b b h.columns hl hm
  · rintro L (hl|hl)
    · exact a.compact_member hl
    exact b.compact_member hl
  exact fun w hw => a.separates hf w (fun M hm => hw M (Or.inl hm))

end Pythagorean.Cross

