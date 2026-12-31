import Mathlib

/-!
# Joins of the factors indexed by sets of coordinates
-/

noncomputable section

namespace Pythagorean.Removal

open Set MeasurableSpace
open scoped Classical

variable {J Ω : Type} {F : Finset J → MeasurableSpace Ω}
    {D : Finset (Finset J)} {S T : Finset J} {U : MeasurableSpace Ω}

abbrev joined (F : Finset J → MeasurableSpace Ω) (D : Finset (Finset J)) :=
  ⨆ S ∈ D, F S

abbrev part (F : Finset J → MeasurableSpace Ω) (D : Finset (Finset J)) (T : Finset J) :=
  joined F (D.filter (· ⊆ T))

theorem member_le (hs : S ∈ D) : F S ≤ joined F D :=
  le_iSup₂_of_le S hs le_rfl

theorem joined_le (h : ∀ s ∈ D, F s ≤ U) : joined F D ≤ U := iSup₂_le h

theorem part_member (hs : S ∈ D) (ht : S ⊆ T) : F S ≤ part F D T :=
  member_le (Finset.mem_filter.mpr ⟨hs,ht⟩)

theorem part_le : part F D T ≤ joined F D :=
  joined_le fun _ h => member_le (Finset.mem_filter.mp h).1

theorem part_mono (h : Monotone F) : part F D T ≤ F T :=
  joined_le fun _ hv => h (Finset.mem_filter.mp hv).2

theorem present (hs : S ∈ D) (ht : S ⊆ T) :
    part F D T = part F (D.erase S) T ⊔ F S := by
  refine le_antisymm (joined_le ?_) (sup_le (joined_le ?_) (part_member hs ht))
  · intro V hV
    obtain ⟨hm,hu⟩ := Finset.mem_filter.mp hV
    by_cases he : V = S
    · subst V
      exact le_sup_right
    exact (part_member (F := F) (Finset.mem_erase.mpr ⟨he,hm⟩) hu).trans le_sup_left
  intro V hV
  obtain ⟨hm,hu⟩ := Finset.mem_filter.mp hV
  exact part_member (Finset.mem_of_mem_erase hm) hu

theorem absent (ht : ¬ S ⊆ T) : part F D T = part F (D.erase S) T := by
  unfold part
  apply congrArg (joined F)
  ext V
  simp only [Finset.mem_filter,Finset.mem_erase]
  exact ⟨fun h => ⟨⟨fun e => ht (e ▸ h.2),h.1⟩,h.2⟩,fun h => ⟨h.1.2,h.2⟩⟩

def Early (D : Finset (Finset J)) := ∀ V ∈ D, ∀ U, U ⊆ V → U ∈ D

def Last (D : Finset (Finset J)) (S : Finset J) := ∀ V ∈ D, S ⊆ V → V = S

theorem Early.erase (h : Early D) (hm : Last D S) : Early (D.erase S) := by
  intro V hV U hu
  obtain ⟨hn,hv⟩ := Finset.mem_erase.mp hV
  exact Finset.mem_erase.mpr ⟨fun he => hn (hm V hv (he ▸ hu)),h V hv U hu⟩

theorem has_last (h : D.Nonempty) : ∃ S ∈ D, Last D S := by
  obtain ⟨S,hs,hh⟩ := Finset.exists_max_image D Finset.card h
  exact ⟨S,hs,fun V hv ht => (Finset.eq_of_subset_of_card_le ht (hh V hv)).symm⟩

end Pythagorean.Removal

