import Pythagorean.FreeOutputs

/-!
# Each product of independent choices gives an independent grid of inputs
-/

noncomputable section

namespace Pythagorean.Faces

open Set Filter

variable {d : ℕ} {X K J : Type} [Field K] {η : D →* Kˣ}
  {w : Presentation (Variables d) K η} {P : Ultrafilter X} {S : Set (X → K)}
  {π : J → X → Sample (Variables d)}

def gridEntries (w : Presentation (Variables d) K η) (π : J → X → Sample (Variables d))
    (a : J × w.topList) := inputs w (π a.1) a.2

def otherEntries (w : Presentation (Variables d) K η) (π : J → X → Sample (Variables d))
    (j : J) := {g | ∃ k, k ≠ j ∧ ∃ f, inputs w (π k) f = g}

theorem Least.free_grid (hw : Least w)
    (h : ∀ j, CanFreeze P (π j) (S ∪ otherEntries w π j) (range (inputs w (π j))))
    (he : ∀ j, ∀ᶠ x in (P : Filter X), π j x ∈ w.E)
    (hg : ∀ j f, f ∈ w.S → f ∈ Sides d K → f ∘ π j ∈ S) :
    FreeValues (Generated P S) (sampleMap P ∘ gridEntries w π) := by
  rintro ⟨j,f⟩ h'
  let U := S ∪ otherEntries w π j
  let F := inputs w (π j) '' {f}ᶜ
  let B := Generated P U
  let T := sampleMap P '' F
  have hB : Generated P S ≤ B :=
    generated_le fun g h => mem_generated P (Or.inl h)
  have hf : sampleMap P (inputs w (π j) f) ∈ acl B T := by
    rw [mem_acl] at h' ⊢
    refine algebraic_mono (hull_le (hB.trans base_le_hull) ?_) h'
    rintro _ ⟨⟨k,g⟩,hk,rfl⟩
    by_cases hkj : k = j
    · subst k
      have hn : g ≠ f := fun hgf => hk (Prod.ext rfl hgf)
      exact subset_hull ⟨_,⟨g,hn,rfl⟩,rfl⟩
    exact base_le_hull (mem_generated P (Or.inr ⟨k,hkj,g,rfl⟩))
  have hy : sampleMap P (sumValue η ∘ π j) ∈ acl B T := by
    apply w.output_over (he j)
    · intro g
      by_cases hgf : g = f
      · rwa [hgf]
      exact subset_acl ⟨_,⟨g,hgf,rfl⟩,rfl⟩
    exact fun g h' hu => mem_acl_base (hB (mem_generated P (hg j g h' hu)))
  letI := w.top_finite.fintype
  have hu := hw.freeze_bound ((h j).mono Subset.rfl
    (show F ⊆ range (inputs w (π j)) from image_subset_range _ _))
    ((Set.toFinite _).image _) hy
  have hs : w.topList.ncard ≤ ({f}ᶜ : Set w.topList).ncard :=
    hu.trans (ncard_image_le (Set.toFinite _))
  rw [ncard_compl,ncard_singleton,Nat.card_coe_set_eq] at hs
  have hp := (ncard_pos w.top_finite).mpr ⟨f.val,f.property⟩
  omega

end Pythagorean.Faces

