import Pythagorean.FinitePowers

/-!
# Simple extensions of exponent one

For a missing element x, choose a maximal intermediate field missing x.
If the larger field has exponent one over the base, it is generated over
this maximal field by x.
-/

noncomputable section

namespace Pythagorean.Faces

open Set Polynomial

variable {E : Type} [Field E] {L K A : Subfield E} {x y : E}
    {p : ℕ} [Fact p.Prime] [CharP E p]

theorem height_one_minpoly (hx : x ∉ K) (hp : x^p ∈ K) :
    minpoly K x = X^p - C (⟨x^p,hp⟩ : K) := by
  have hn : ∀ b : K, b ^ p ≠ (⟨x^p,hp⟩ : K) := by
    intro b he
    have he' : frobenius E p (b:E) = frobenius E p x := congrArg Subtype.val he
    exact hx ((frobenius E p).injective he' ▸ b.property)
  have hir := X_pow_sub_C_irreducible_of_prime (Fact.out : p.Prime) hn
  refine (minpoly.eq_of_irreducible_of_monic hir ?_
    (monic_X_pow_sub_C _ (NeZero.pos p).ne')).symm
  rw [map_sub,map_pow,aeval_X,aeval_C]
  exact sub_self _

theorem height_one_integral (hp : x^p ∈ K) : IsIntegral K x := by
  have hs : ∃ n : ℕ, x^(p^n) ∈ K := ⟨1,by rwa [pow_one]⟩
  obtain ⟨n,hn⟩ := hs
  have hd : (minpoly K x).natSepDegree = 1 :=
    (minpoly.natSepDegree_eq_one_iff_pow_mem p).mpr ⟨n,⟨_,hn⟩,rfl⟩
  by_contra h
  simp only [minpoly.eq_zero h,Polynomial.natSepDegree_zero,zero_ne_one] at hd

theorem height_one_rank (hx : x ∉ K) (hp : x^p ∈ K) :
    Module.finrank K (IntermediateField.adjoin K ({x} : Set E)) = p := by
  rw [IntermediateField.adjoin.finrank (height_one_integral hp),height_one_minpoly hx hp,
    natDegree_X_pow_sub_C]

theorem maximal_avoiding (hl : L ≤ A) (hx : x ∉ L) :
    ∃ K, L ≤ K ∧ K ≤ A ∧ x ∉ K ∧
      ∀ y ∈ A, y ∉ K → x ∈ hull K {y} := by
  let s := {B : Subfield E | B ≤ A ∧ x ∉ B}
  have hh : ∀ c ⊆ s, IsChain (· ≤ ·) c → ∀ y ∈ c, ∃ ub ∈ s, ∀ z ∈ c, z ≤ ub := by
    intro c hc h y hy
    refine ⟨sSup c,⟨sSup_le (fun _ hz => (hc hz).1),?_⟩,fun _ hz => le_sSup hz⟩
    intro hx'
    obtain ⟨B,hb,he⟩ := (Subfield.mem_sSup_of_directedOn ⟨y,hy⟩ h.directedOn).mp hx'
    exact (hc hb).2 he
  obtain ⟨K,hk,⟨hka,hx'⟩,hm⟩ := zorn_le_nonempty₀ s hh L ⟨hl,hx⟩
  refine ⟨K,hk,hka,hx',?_⟩
  intro y hy hn
  by_contra h
  have ht : hull K {y} ∈ s := ⟨hull_le hka (singleton_subset_iff.mpr hy),h⟩
  exact hn (hm ht base_le_hull (subset_hull (mem_singleton y)))

theorem height_one_simple (hl : L ≤ A) (hp : powered p 1 A ≤ L)
    (ha : x ∈ A) (hx : x ∉ L) :
    ∃ K, L ≤ K ∧ K ≤ A ∧ x ∉ K ∧ x^p ∈ K ∧ A = hull K {x} := by
  obtain ⟨K,hk,hka,hx',hm⟩ := maximal_avoiding hl hx
  have hw (t : E) (ht : t ∈ A) : t^p ∈ K := by
    have hs : t^(p^1) ∈ K := hk (hp (Subfield.mem_map.mpr ⟨t,ht,rfl⟩))
    rwa [pow_one] at hs
  refine ⟨K,hk,hka,hx',hw _ ha,le_antisymm ?_ (hull_le hka (singleton_subset_iff.mpr ha))⟩
  intro y hy
  by_cases hs : y ∈ K
  · exact base_le_hull hs
  have he : IntermediateField.adjoin K {x} ≤ IntermediateField.adjoin K {y} :=
    IntermediateField.adjoin_le_iff.mpr (singleton_subset_iff.mpr (hm y hy hs))
  let := IntermediateField.adjoin.finiteDimensional (height_one_integral (hw _ hy))
  have ht := IntermediateField.eq_of_le_of_finrank_eq he
    ((height_one_rank hx' (hw _ ha)).trans (height_one_rank hs (hw _ hy)).symm)
  exact ht.ge (IntermediateField.mem_adjoin_simple_self K y)

end Pythagorean.Faces

