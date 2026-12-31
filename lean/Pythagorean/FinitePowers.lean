import Pythagorean.PerfectJoin

/-!
# Finiteness over the field of Frobenius powers

If B is the separable closure of k(S), adjoining S to the subfield of
p^n-th powers already generates B. The remaining extension would be at
once separable and purely inseparable.
-/

noncomputable section

namespace Pythagorean.Faces

open Set

variable {E : Type} [Field E] {A L B : Subfield E} {x : E} {S : Set E}
    {p n : ℕ} [Fact p.Prime] [CharP E p]

theorem pure_and_separable (h : ∃ n : ℕ, x^(p^n) ∈ L) (hs : x ∈ sep L) : x ∈ L := by
  obtain ⟨m,hm⟩ := h
  have hd : (minpoly L x).natSepDegree = 1 :=
    (minpoly.natSepDegree_eq_one_iff_pow_mem p).mpr ⟨m,⟨_,hm⟩,rfl⟩
  rw [(mem_sep.mp hs).natSepDegree_eq_natDegree,minpoly.natDegree_eq_one_iff] at hd
  obtain ⟨y,rfl⟩ := hd
  exact y.property

theorem pure_over_powered (p n : ℕ) [Fact p.Prime] [CharP E p] (B : Subfield E) :
    Pure p (powered p n B) B :=
  fun x hx => ⟨n,Subfield.mem_map.mpr ⟨x,hx,rfl⟩⟩

theorem recover_generators (ha : A ≤ L) (hl : L ≤ B) (hb : B = sep (hull A S))
    (hp : Pure p L B) : B = hull L S := by
  have hs : S ⊆ B := by
    rw [hb]
    exact fun _ h => le_sep _ (subset_hull h)
  have ht : B ≤ sep (hull L S) := hb.le.trans (sep_mono
    (hull_le (ha.trans base_le_hull) subset_hull))
  exact le_antisymm (fun _ h => pure_and_separable ((hp.mono base_le_hull) _ h) (ht h))
    (hull_le hl hs)

def FiniteAbove (L B : Subfield E) :=
  ∃ h : L ≤ B, FiniteDimensional L (Subfield.extendScalars h)

theorem finite_above_hull (hs : S.Finite) (hi : ∀ x ∈ S, IsAlgebraic L x) :
    FiniteAbove L (hull L S) := by
  letI := hs.fintype
  exact ⟨base_le_hull,IntermediateField.finiteDimensional_adjoin (K := L) (S := S)
    (fun x h => (hi x h).isIntegral)⟩

theorem finite_over_powers (p n : ℕ) [Fact p.Prime] [CharP E p]
    [IsAlgClosed A] (hs : S.Finite) (hb : B = sep (hull A S)) :
    FiniteAbove (powered p n B) B := by
  have ha : A ≤ B := (base_le_hull.trans (le_sep (hull A S))).trans_eq hb.symm
  have h₁ : A ≤ powered p n B :=
    (powered_closed p n A).symm.le.trans (powered_mono ha)
  have h₂ := pure_over_powered p n B
  have he := recover_generators h₁ (powered_le n) hb h₂
  suffices FiniteAbove (powered p n B) (hull (powered p n B) S) from
    (congrArg (FiniteAbove (powered p n B)) he).mpr this
  apply finite_above_hull hs
  intro x hx
  have hx' : x ∈ B := he.symm.le (subset_hull hx)
  have hd : (minpoly (powered p n B) x).natSepDegree = 1 := by
    obtain ⟨m,hm⟩ := h₂ _ hx'
    exact (minpoly.natSepDegree_eq_one_iff_pow_mem p).mpr ⟨m,⟨_,hm⟩,rfl⟩
  by_contra hn
  have hni : ¬ IsIntegral (powered p n B) x := fun h => hn h.isAlgebraic
  simp only [minpoly.eq_zero hni,Polynomial.natSepDegree_zero,zero_ne_one] at hd

end Pythagorean.Faces

