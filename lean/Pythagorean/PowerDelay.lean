import Pythagorean.PerfectJoin

/-!
# Delays as inclusions between subfields
-/

noncomputable section

namespace Pythagorean.Faces

open Set

variable {E : Type} [Field E] {p m n : ℕ} [Fact p.Prime] [CharP E p]
    {k L A : Subfield E} {S : Set E}

theorem Delay.powered (h : Delay p n L S) (hk : k ≤ L) :
    Faces.powered p n (sep (hull k S)) ≤ sep L := by
  intro x hx
  obtain ⟨y,hy,rfl⟩ := Subfield.mem_map.mp hx
  exact sep_trans le_rfl (map_sep (L := sep L) (iterateFrobenius E p n)
    (fun _ ht => h.after_adjoining hk _ ht) hy)

theorem powered_sep [IsAlgClosed E] (p n : ℕ) [Fact p.Prime] [CharP E p] (A : Subfield E) :
    powered p n (sep A) = sep (powered p n A) := by
  let f := iterateFrobeniusEquiv E p n
  refine le_antisymm ?_ ?_
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := Subfield.mem_map.mp hx
    exact map_sep (iterateFrobenius E p n) (fun t ht => Subfield.mem_map.mpr ⟨t,ht,rfl⟩) hy
  intro x hx
  have ha : ∀ t ∈ powered p n A, f.symm.toRingHom t ∈ A := by
    intro t ht
    obtain ⟨y,hy,rfl⟩ := Subfield.mem_map.mp ht
    change f.symm (f y) ∈ A
    rwa [RingEquiv.symm_apply_apply]
  exact Subfield.mem_map.mpr ⟨_,map_sep f.symm.toRingHom ha hx,f.apply_symm_apply _⟩

theorem powered_add (p m n : ℕ) [Fact p.Prime] [CharP E p] (A : Subfield E) :
    powered p (m+n) A = powered p m (powered p n A) := by
  ext x
  constructor
  · intro hx
    obtain ⟨t,ht,rfl⟩ := Subfield.mem_map.mp hx
    exact Subfield.mem_map.mpr ⟨_,Subfield.mem_map.mpr ⟨t,ht,rfl⟩,
      (iterateFrobenius_add_apply E p m n t).symm⟩
  intro hx
  obtain ⟨t,ht,rfl⟩ := Subfield.mem_map.mp hx
  obtain ⟨y,hy,rfl⟩ := Subfield.mem_map.mp ht
  exact Subfield.mem_map.mpr ⟨y,hy,iterateFrobenius_add_apply E p m n y⟩

theorem powered_zero (p : ℕ) [Fact p.Prime] [CharP E p] (A : Subfield E) :
    powered p 0 A = A := by
  refine le_antisymm (powered_le _) ?_
  intro x hx
  apply Subfield.mem_map.mpr
  exact ⟨x,hx,by change x^(p^0) = x; simp⟩

theorem powered_cancel (h : powered p n A ≤ powered p n L) : A ≤ L := by
  intro x hx
  obtain ⟨y,hy,he⟩ := Subfield.mem_map.mp (h (Subfield.mem_map.mpr ⟨x,hx,rfl⟩))
  exact (iterateFrobenius E p n).injective he ▸ hy

end Pythagorean.Faces

