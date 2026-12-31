import Pythagorean.GroupBoxes

/-!
# Normalized overlap of a finite set with a translate
-/

noncomputable section

namespace Pythagorean.Spectrum

open Finset

def inside (F : Finset D) (q : D) : Finset D := F.filter fun x => q*x ∈ F

def coefficient (F : Finset D) (q : D) : ℝ := ((inside F q).card:ℝ) / F.card

theorem inside_image (F : Finset D) (q : D) :
    (inside F q).image (fun x => q*x) = F ∩ F.image (fun x => q*x) := by
  ext x
  constructor
  · intro h
    obtain ⟨y,hy,rfl⟩ := mem_image.mp h
    obtain ⟨ha,hb⟩ := mem_filter.mp hy
    exact mem_inter.mpr ⟨hb,mem_image.mpr ⟨y,ha,rfl⟩⟩
  · intro h
    obtain ⟨ha,hb⟩ := mem_inter.mp h
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
    exact mem_image.mpr ⟨y,mem_filter.mpr ⟨hy,ha⟩,rfl⟩

theorem overlap_count {F U : Finset D} (q : D) (h : F ⊆ U)
    (he : ∀ x ∈ F, q*x ∈ U) : F.card + F.card ≤ U.card + (inside F q).card := by
  let g := fun x : D => q*x
  have hi : Function.Injective g := fun _ _ e => mul_left_cancel e
  have hs : F ∪ F.image g ⊆ U := by
    intro x hx
    rcases mem_union.mp hx with hx | hx
    · exact h hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact he y hy
  have hh := card_union_add_card_inter F (F.image g)
  rw [card_image_of_injective _ hi,show F ∩ F.image g = _ from (inside_image F q).symm,
    card_image_of_injective _ hi] at hh
  exact hh ▸ Nat.add_le_add_right (card_le_card hs) _

theorem overlap_approx (s : Finset D) (ε : ℝ) (he : 0 < ε) :
    ∃ F : Finset D, 0 < F.card ∧ ∀ q ∈ s, |coefficient F q - 1| ≤ ε := by
  obtain ⟨F,U,hF,hf,hs,hU⟩ := small_expansion s ε he
  refine ⟨F,hF,?_⟩
  intro q hq
  have hp : (0:ℝ) < F.card := by exact_mod_cast hF
  have h₁ : (F.card:ℝ) + F.card ≤ U.card + (inside F q).card := by
    exact_mod_cast overlap_count q hf (hs q hq)
  have h₂ : ((inside F q).card:ℝ) ≤ F.card := by
    exact_mod_cast (card_filter_le F (fun x => q*x ∈ F))
  unfold coefficient
  rw [abs_le,le_sub_iff_add_le,sub_le_iff_le_add,le_div_iff₀ hp,div_le_iff₀ hp]
  constructor <;> nlinarith

theorem coefficient_one {F : Finset D} (h : 0 < F.card) : coefficient F 1 = 1 := by
  have hh : inside F 1 = F := by ext; simp [inside]
  rw [coefficient,hh,div_self (by positivity)]

end Pythagorean.Spectrum
