import Pythagorean.TripleRecovery
import Pythagorean.ArithRelation

/-!
# Selecting separated occurrences of a positive weighted event
-/

noncomputable section

namespace Pythagorean.Recovery

open Set Filter

variable {H ι : Type} [CommGroup H] {η : D →* H}
  {u : ι → Weights} {P : Ultrafilter ι} {E : Set Param}

structure Diffuse (η : D →* H) (u : ι → Weights) (P : Ultrafilter ι) : Prop where
  first : ∀ x, Rare u P {p | η (legOne p) = x}
  second : ∀ x, Rare u P {p | η (legTwo p) = x}
  ratio : ∀ x, Rare u P {p | η (legRatio p) = x}

def sepOn (η : D →* H) (s : Finset Param) : Prop :=
  ∀ p ∈ s, ∀ j ∈ s, p ≠ j → η (legOne p) ≠ η (legOne j) ∧
    η (legTwo p) ≠ η (legTwo j) ∧ η (legRatio p) ≠ η (legRatio j)

theorem Diffuse.select (hd : Diffuse η u P) (he : ¬ Rare u P E) (n : ℕ) :
    ∃ s : Finset Param, s.card = n ∧ (s : Set Param) ⊆ E ∧ sepOn η s := by
  classical
  induction n with
  | zero => exact ⟨∅,by simp,by simp,by simp [sepOn]⟩
  | succ n ih =>
    obtain ⟨s,hs,hE,hsep⟩ := ih
    let bad := fun j : Param =>
      {p | η (legOne p) = η (legOne j)} ∪ {p | η (legTwo p) = η (legTwo j)} ∪
      {p | η (legRatio p) = η (legRatio j)}
    have hr : Rare u P (⋃ j ∈ s, bad j) :=
      Rare.finiteUnion fun j _ => ((hd.first _).union (hd.second _)).union (hd.ratio _)
    obtain ⟨p,hp,hn⟩ := not_subset.mp (show ¬ E ⊆ ⋃ j ∈ s, bad j from fun h => he (hr.mono h))
    have hne (j) (hj : j ∈ s) : η (legOne p) ≠ η (legOne j) ∧
        η (legTwo p) ≠ η (legTwo j) ∧ η (legRatio p) ≠ η (legRatio j) := by
      have h₀ : p ∉ bad j := fun hh => hn (mem_iUnion₂.mpr ⟨j,hj,hh⟩)
      simp only [bad,mem_union,mem_ofPred_eq] at h₀
      tauto
    have h₀ : p ∉ s := fun h => (hne _ h).1 rfl
    refine ⟨insert p s,by rw [Finset.card_insert_of_notMem h₀,hs],?_,?_⟩
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact hp
      · exact hE hj
    · intro a ha b hb h
      rcases Finset.mem_insert.mp ha with rfl | ha' <;>
        rcases Finset.mem_insert.mp hb with rfl | hb'
      · exact (h rfl).elim
      · exact hne _ hb'
      · exact ⟨(hne _ ha').1.symm,(hne _ ha').2.1.symm,(hne _ ha').2.2.symm⟩
      · exact hsep _ ha' _ hb' h

theorem sepOn.separated {s : Finset Param} (h : sepOn η s) :
    Separated (fun p : s => η (legOne p.val)) (fun p : s => η (legTwo p.val)) := by
  have hn (p j : s) (h₀ : p ≠ j) := h _ p.2 _ j.2 (fun he => h₀ (Subtype.ext he))
  refine ⟨fun p j e => Classical.byContradiction fun h₀ => (hn p j h₀).1 e,
    fun p j e => Classical.byContradiction fun h₀ => (hn p j h₀).2.1 e,?_⟩
  intro p j he
  by_contra h₀
  apply (hn p j h₀).2.2
  have hr (p) : η (legRatio p) = η (legOne p) / η (legTwo p) := by
    rw [show legRatio p = legOne p / legTwo p from (legOne_div_legTwo p).symm,map_div]
  rw [hr,hr]
  exact he

end Pythagorean.Recovery
