import Pythagorean.PrincipalHeavy

/-!
# Rectangles of heavy prefixes

Use the whole subgroup in a slot to leave that slot unrestricted.
-/

noncomputable section

namespace Pythagorean.Principal

open Set
open scoped Classical

variable {I G : Type} [CommGroup G] {μ : Mass (I → G)} {η : ℝ}

theorem same_top (a b : G) : Same ⊤ a b := Subgroup.mem_top _

theorem heavy_top (hm : μ univ = 1) (he : η ≤ 1) (i : I) (x : I → G) :
    Heavy μ η i ⊤ x := by
  have h : cell i ⊤ (x i) = univ := eq_univ_of_forall fun y => same_top (y i) (x i)
  rwa [Heavy,h,hm]

def allHeavy (μ : Mass (I → G)) (η : ℝ) (H : I → Subgroup G) (x : I → G) :=
  ∀ i, Heavy μ η i (H i) x

def boxAt (H : I → Subgroup G) (x u : I → G) := ∀ i, Same (H i) (x i) (u i)

variable [Fintype I]

theorem heavy_boxes (hm : μ univ = 1) (he : 0 < η) (H : I → Subgroup G) :
    ∃ t : Finset (I → G), t.card ≤ (budget η)^Fintype.card I ∧
      ∀ x, allHeavy μ η H x ↔ ∃ u ∈ t, boxAt H x u := by
  choose s hs hc hx using fun i => heavy_list hm he i (H i)
  let Z := ∀ i, ↥(s i)
  choose v hv using fun i (E : s i) => hc i E.val E.property
  let p := fun z : Z => fun i => v i (z i)
  refine ⟨Finset.univ.image p,Finset.card_image_le.trans ?_,fun x => ?_⟩
  · rw [Finset.card_univ]
    change Fintype.card (∀ i, ↥(s i)) ≤ _
    rw [Fintype.card_pi]
    simp only [Fintype.card_coe]
    exact (Finset.prod_le_prod' (fun i _ => hs i)).trans_eq
      (by rw [Finset.prod_const,Finset.card_univ])
  constructor
  · intro h
    choose E hE hm' using fun i => (hx i x).mp (h i)
    let z : Z := fun i => ⟨E i,hE i⟩
    refine ⟨p z,Finset.mem_image.mpr ⟨z,Finset.mem_univ _,rfl⟩,fun i => ?_⟩
    change x ∈ cell i (H i) (v i (z i))
    rw [← hv]
    exact hm' i
  rintro ⟨_,hu,hb⟩ i
  obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hu
  refine (hx i x).mpr ⟨(z i).val,(z i).property,?_⟩
  rw [hv]
  exact hb i

def boxesCost (I : Type) [Fintype I] (η : ℝ) :=
  ((1:ℝ)+1)^((budget η)^Fintype.card I)+1

theorem control_on_boxes (hm : μ univ = 1) (he : 0 < η) (H : I → Subgroup G)
    {E : Set (I → G)} (h : ∀ u, Cosetal {x | x ∈ E ∧ boxAt H x u}) :
    Control (boxesCost I η) {x | x ∈ E ∧ allHeavy μ η H x} := by
  obtain ⟨t,ht,hx⟩ := heavy_boxes hm he H
  have hh : {x | x ∈ E ∧ allHeavy μ η H x} = {x | ∃ u ∈ t, x ∈ E ∧ boxAt H x u} := by
    ext x
    simp only [mem_ofPred_eq,hx]
    exact ⟨fun ⟨h₁,u,hu,h₂⟩ => ⟨u,hu,h₁,h₂⟩,fun ⟨u,hu,h₁,h₂⟩ => ⟨h₁,u,hu,h₂⟩⟩
  rw [hh]
  exact Control.some_of_card ht zero_le_one (P := fun u x => x ∈ E ∧ boxAt H x u)
    fun u _ => Control.coset (h u)

end Pythagorean.Principal

