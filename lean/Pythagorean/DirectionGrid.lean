import Pythagorean.ArrayPlane

/-!
# Full product grids of independent directions

For each coordinate choose an independent triple of lattice directions.
The tuples on every subgrid inherit independence by restriction.
-/

noncomputable section

namespace Pythagorean.Faces

open Set Function

variable {I J E R : Type} [Field E] {F : Subfield E}

theorem FreeValues.comp {f : I → E} (h : FreeValues F f) {g : J → I}
    (hg : Injective g) : FreeValues F (f ∘ g) := by
  intro i hi
  apply h (g i)
  refine acl_mono ?_ hi
  rintro _ ⟨j,hj,rfl⟩
  exact ⟨g j,fun he => hj (hg he),rfl⟩

abbrev DirectionsAt (I : Type) := I → Fin 3 → Axis

def BasisDirections (t : DirectionsAt I) := ∀ i, Lin3 (t i 0) (t i 1) (t i 2)

def atGrid (t : DirectionsAt I) (z : I → Fin 3) := fun i => t i (z i)

theorem BasisDirections.live {t : DirectionsAt I} (ht : BasisDirections t) (z : I → Fin 3) :
    Live (atGrid t z) := by
  intro i
  change t i (z i) ≠ 0
  rcases (show z i = 0 ∨ z i = 1 ∨ z i = 2 by omega) with h|h|h
  · rw [h]; exact (ht i).first_two.left
  · rw [h]; exact (ht i).first_two.right
  rw [h]; exact (ht i).first_last.right

theorem complete_direction {a : Axis} (ha : a ≠ 0) :
    ∃ t : Fin 3 → Axis, Lin3 (t 0) (t 1) (t 2) ∧ t 0 = a := by
  obtain ⟨b,hb⟩ := (generic_pair ha).exists
  obtain ⟨c,hc⟩ := hb.generic_triple.exists
  exact ⟨![a,b,c],hc,rfl⟩

theorem complete_position {v : Position I} (hv : Live v) :
    ∃ t : DirectionsAt I, BasisDirections t ∧ ∀ i, t i 0 = v i := by
  choose t ht he using fun i => complete_direction (hv i)
  exact ⟨t,ht,he⟩

def GridFree (F : Subfield E) (W : Position I → J → E) :=
  ∀ t : DirectionsAt I, BasisDirections t →
    FreeValues F (fun x : (I → Fin 3) × J => W (atGrid t x.1) x.2)

open Classical in
def block (W : Position I → J → E) (v : Position I) :=
  if Live v then range (W v) else ∅

omit [Field E] in
theorem block_live {W : Position I → J → E} {v : Position I} (hv : Live v) :
    block W v = range (W v) := if_pos hv

omit [Field E] in
theorem block_zero (W : Position I → J → E) (v : Position I) (hv : ¬ Live v) :
    block W v = ∅ := if_neg hv

namespace GridFree

variable {W : Position I → J → E} (h : GridFree F W)
include h

theorem one {v : Position I} (hv : Live v) : FreeValues F (W v) := by
  obtain ⟨t,ht,he⟩ := complete_position hv
  have hh := (h t ht).comp (g := fun j : J => ((0 : I → Fin 3),j))
    (fun _ _ h => congrArg Prod.snd h)
  have ht' : atGrid t 0 = v := funext he
  simpa only [Function.comp_def,ht'] using hh

theorem minor_rank [Fintype J] [Fintype R] {t : DirectionsAt I} (ht : BasisDirections t)
    {c : R → I → Fin 3} (hc : Injective c) {S : Set E}
    (hs : ∀ z, block W (atGrid t (c z)) ⊆ S) :
    (↑(Fintype.card R * Fintype.card J) : ℕ∞) ≤ (geom F).eRk S := by
  let g := fun p : R × J => (c p.1,p.2)
  have hg : Injective g := fun _ _ he =>
    Prod.ext (hc (congrArg (fun x : (I → Fin 3) × J => x.1) he))
      (congrArg (fun x : (I → Fin 3) × J => x.2) he)
  have hi := ((h t ht).comp hg).rank
  rw [Fintype.card_prod] at hi
  rw [← hi]
  apply (geom F).eRk_mono
  rintro _ ⟨⟨z,j⟩,rfl⟩
  have he := hs z
  rw [block_live (ht.live _)] at he
  exact he (mem_range_self j)

end GridFree

end Pythagorean.Faces

