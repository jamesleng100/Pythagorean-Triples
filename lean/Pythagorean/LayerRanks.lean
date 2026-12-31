import Pythagorean.LayerSets

/-!
# Finite ranks and cardinalities on stacks
-/

noncomputable section

namespace Pythagorean.Faces

open Set Filter

variable {E : Type} [Field E] {A : Subfield E} {S : Set E} {r : ℕ}

omit [Field E] in
theorem enumerate_size (h : S.encard = r) :
    ∃ x : Fin r → E, Function.Injective x ∧ range x = S := by
  let := (finite_of_encard_eq_coe h).fintype
  have hc : Fintype.card S = r := by
    rw [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
    exact_mod_cast ((Set.toFinite S).cast_ncard_eq.trans h)
  let e := Fintype.equivFinOfCardEq hc
  refine ⟨fun i => (e.symm i).val,Subtype.val_injective.comp e.symm.injective,?_⟩
  ext x
  exact ⟨by rintro ⟨i,rfl⟩; exact (e.symm i).property,
    fun hx => ⟨e ⟨x,hx⟩,by simp only [e.symm_apply_apply]⟩⟩

theorem free_of_rank (h : (r:ℕ∞) ≤ (geom A).eRk S) :
    ∃ x : Fin r → E, FreeValues A x ∧ range x ⊆ S := by
  obtain ⟨T,ht,hi,hc⟩ := Matroid.le_eRk_iff.mp h
  obtain ⟨x,hx,he⟩ := enumerate_size hc
  subst T
  refine ⟨x,?_,ht⟩
  intro i hs
  apply hi.notMem_closure_sdiff_of_mem (mem_range_self i)
  refine acl_mono ?_ hs
  rintro _ ⟨j,hj,rfl⟩
  exact ⟨mem_range_self _,fun h => hj (hx h)⟩

namespace Layer

variable {M X K : Type} [Field K] {P : Ultrafilter M} {Q : M → Ultrafilter X}
  {F : Fields Q K} {T : ∀ m, Set (Values (Q m) K)}

theorem gather_rank (h : ∀ᶠ m in (P : Filter M), (r:ℕ∞) ≤ (geom (F m)).eRk (T m)) :
    (r:ℕ∞) ≤ (geom (field P F)).eRk (gather P T) := by
  classical
  have hs (m : M) := fun hm : (r:ℕ∞) ≤ (geom (F m)).eRk (T m) => free_of_rank hm
  choose! f hf ht using hs
  let x := fun i => pack P (fun m => f m i)
  have hi : FreeValues (field P F) x :=
    free (Y := f) (fun _ => cut_pack P _) (h.mono hf)
  have he : range x ⊆ gather P T := by
    rintro _ ⟨i,rfl⟩
    exact mem_gather.mpr (((cut_pack P _).and h).mono
      fun m hh => ht m hh.2 ⟨i,hh.1.symm⟩)
  have hh := (geom (field P F)).eRk_mono he
  rwa [hi.rank,Fintype.card_fin] at hh

theorem cut_injective {J : Type} [Finite J] {f : J → Whole P Q K} (h : Function.Injective f) :
    ∀ᶠ m in (P : Filter M), Function.Injective (fun j => cut (f j) m) := by
  have ht (i j : J) : ∀ᶠ m in (P : Filter M), cut (f i) m = cut (f j) m → i = j := by
    by_cases he : i = j
    · exact Eventually.of_forall fun _ _ => he
    have hn : ∀ᶠ m in (P : Filter M), cut (f i) m ≠ cut (f j) m :=
      Ultrafilter.compl_mem_iff_notMem.mpr fun hs => he (h (eq_iff.mpr hs))
    exact hn.mono fun _ hh h' => (hh h').elim
  filter_upwards [eventually_all.mpr (fun i => eventually_all.mpr (ht i))] with m hm
  exact fun i j => hm i j

theorem gather_size (h : ∀ᶠ m in (P : Filter M), (T m).encard ≤ r) :
    (gather P T).encard ≤ r := by
  by_contra! hn
  have hc : ((r+1:ℕ):ℕ∞) ≤ (gather P T).encard := by
    rw [Nat.cast_add,Nat.cast_one]
    exact ENat.natCast_add_one_le_iff.mpr hn
  obtain ⟨S,hs,he⟩ := exists_subset_encard_eq hc
  obtain ⟨f,hf,hh⟩ := enumerate_size he
  subst S
  have hv (i : Fin (r+1)) := mem_gather.mp (hs (mem_range_self i))
  obtain ⟨m,hm,hi,ht⟩ := (h.and ((cut_injective hf).and (eventually_all.mpr hv))).exists
  have hw : range (fun j => cut (f j) m) ⊆ T m := range_subset_iff.mpr ht
  have hb := (ncard_le_ncard hw (finite_of_encard_le_coe hm)).trans
    (encard_le_coe_iff_finite_ncard_le.mp hm).2
  rw [ncard_range_of_injective hi,Nat.card_eq_fintype_card,Fintype.card_fin] at hb
  omega

end Layer

end Pythagorean.Faces

