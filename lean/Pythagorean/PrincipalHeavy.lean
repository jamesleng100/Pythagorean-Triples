import Pythagorean.PrincipalCells

/-!
# A uniformly bounded list of heavy cells at any one level
-/

noncomputable section

namespace Pythagorean.Principal

open Set
open scoped Classical

variable {I G : Type} [CommGroup G] {μ : Mass (I → G)} {η : ℝ}

def budget (η : ℝ) : ℕ := ⌊1 / η⌋₊

def heavyCells (μ : Mass (I → G)) (η : ℝ) (i : I) (H : Subgroup G) :=
  {E | (∃ a, E = cell i H a) ∧ η ≤ μ E}

theorem heavy_list (hm : μ univ = 1) (he : 0 < η) (i : I) (H : Subgroup G) :
    ∃ s : Finset (Set (I → G)), s.card ≤ budget η ∧ (∀ E ∈ s, ∃ a, E = cell i H a) ∧
      ∀ x, Heavy μ η i H x ↔ ∃ E ∈ s, x ∈ E := by
  let A := heavyCells μ η i H
  have hb (s : Finset (Set (I → G))) (h : (↑s : Set _) ⊆ A) : s.card ≤ budget η := by
    have hd : ∀ E ∈ s, ∀ F ∈ s, E ≠ F → Disjoint E F := by
      intro E hE F hF hn
      obtain ⟨a,rfl⟩ := (h hE).1
      obtain ⟨b,rfl⟩ := (h hF).1
      exact cell_disjoint hn
    have hh : ∑ _x ∈ s, η ≤ 1 :=
      (Finset.sum_le_sum (fun E hE => (h hE).2)).trans
        ((μ.disjoint_sum s id hd).trans_eq hm)
    rw [Finset.sum_const,nsmul_eq_mul] at hh
    exact Nat.le_floor ((le_div_iff₀ he).mpr hh)
  have hf : A.Finite := by
    by_contra h
    obtain ⟨s,hs,heq⟩ := Set.Infinite.exists_subset_card_eq h (budget η + 1)
    exact (Nat.not_succ_le_self _) (heq ▸ hb s hs)
  have hs : (↑hf.toFinset : Set _) ⊆ A := by simp
  refine ⟨hf.toFinset,hb _ hs,fun E hE => (hs hE).1,fun x => ?_⟩
  constructor
  · intro hx
    exact ⟨cell i H (x i),hf.mem_toFinset.mpr ⟨⟨x i,rfl⟩,hx⟩,Same.refl _ _⟩
  rintro ⟨E,hE,hx⟩
  obtain ⟨⟨a,rfl⟩,hh⟩ := hf.mem_toFinset.mp hE
  unfold Heavy
  rwa [cell_equal i (show Same H (x i) a from hx)]

def heavyCost (η : ℝ) := ((1:ℝ)+1)^budget η+1

theorem control_heavy (hm : μ univ = 1) (he : 0 < η) (i : I) (H : Subgroup G) :
    Control (heavyCost η) {x | Heavy μ η i H x} := by
  obtain ⟨s,hs,hc,hx⟩ := heavy_list hm he i H
  rw [show {x | Heavy μ η i H x} = {x | ∃ E ∈ s, x ∈ E} from Set.ext hx]
  refine Control.some_of_card hs zero_le_one (P := fun E x => x ∈ E) ?_
  intro E hE
  obtain ⟨a,rfl⟩ := hc E hE
  exact Control.coset (cell_coset i H a)

theorem control_light (hm : μ univ = 1) (he : 0 < η) (i : I) (H : Subgroup G) :
    Control (heavyCost η+1) {x | Light μ η i H x} :=
  (control_heavy hm he i H).compl

end Pythagorean.Principal

