import Pythagorean.CodeSeries

/-!
# A scalar criterion for perpendicularity to another active space

It suffices to test a countable array of identities of series.
Both the generators of the spaces and the index set of the
orthonormal family will be allowed to vary.
-/

noncomputable section

namespace Pythagorean.Codes

open Set Submodule ContinuousLinearMap
open scoped InnerProductSpace InnerProduct

variable {H ι : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {v : ι → H}

def Fills (A : Submodule ℂ H) (u : ι → H) : Prop :=
  ∀ x, x ∈ Aᗮ ↔ ∀ i, ⟪u i,x⟫_ℂ = 0

variable {A B : Submodule ℂ H} [A.HasOrthogonalProjection] [B.HasOrthogonalProjection]

theorem Fills.inside {u : ι → H} (hu : Fills A u) (i : ι) : u i ∈ A := by
  rw [← A.orthogonal_orthogonal]
  exact ((Aᗮ).mem_orthogonal' _).mpr fun x hx => (hu x).mp hx i

def ScalarTest {κ : Type} (J : Set ℕ) (v : ℕ → H) (u : ι → H) (w : κ → H) : Prop :=
  ∀ i j, HasSum (J.indicator (fun n => ⟪v n,u i⟫_ℂ * ⟪w j,v n⟫_ℂ)) ⟪w j,u i⟫_ℂ

theorem residual_test {κ : Type} {u : ι → H} {w : κ → H} {J : Set ℕ} {e : ℕ → H}
    (hu : Fills A u) (hw : Fills B w)
    (he : Orthonormal ℂ (fun n : J => e n)) (ha : ∀ n ∈ J, e n ∈ A) :
    (∀ x ∈ A, (∀ n ∈ J, ⟪e n,x⟫_ℂ = 0) → x ∈ Bᗮ) ↔ ScalarTest J e u w := by
  let V := hull (fun n : J => e n)
  have hl : V ≤ A := hull_le fun n => ha _ n.property
  have hs (i j) :
      HasSum (J.indicator (fun n => ⟪e n,u i⟫_ℂ * ⟪w j,e n⟫_ℂ))
        ⟪w j,V.starProjection (u i)⟫_ℂ := by
    apply hasSum_subtype_iff_indicator.mp
    exact series he _ _
  constructor
  · intro h i j
    have hp : u i - V.starProjection (u i) ∈ Bᗮ := by
      refine h _ (A.sub_mem (hu.inside i) (hl (V.orthogonalProjectionOnto (u i)).property)) ?_
      exact fun n hn => normal_iff.mp (V.sub_starProjection_mem_orthogonal (u i)) ⟨n,hn⟩
    have hh := (hw _).mp hp j
    rw [inner_sub_right,sub_eq_zero] at hh
    rw [hh]
    exact hs i j
  intro h x hx hx'
  have hn : x ∈ Vᗮ := normal_iff.mpr fun i => hx' _ i.property
  apply (hw _).mpr
  intro j
  have ht : w j - V.starProjection (w j) ∈ Aᗮ := by
    refine (hu _).mpr fun i => inner_eq_zero_symm.mp ?_
    rw [inner_sub_left,V.inner_starProjection_left_eq_right,sub_eq_zero]
    exact (h i j).unique (hs i j)
  have hh := (A.mem_orthogonal' _).mp ht x hx
  rw [inner_sub_left,(V.mem_orthogonal _).mp hn (V.starProjection (w j)) (V.orthogonalProjectionOnto (w j)).property,
    sub_zero] at hh
  exact hh

end Pythagorean.Codes

