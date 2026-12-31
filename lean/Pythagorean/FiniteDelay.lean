import Pythagorean.PowerDelay
import Pythagorean.MixedFields

/-!
# Uniform powers for finite sets and the last strict inclusion
-/

noncomputable section

namespace Pythagorean.Faces

open Set

variable {E : Type} [Field E] {k L B : Subfield E} {S T : Set E}
    {p m n : ℕ} [Fact p.Prime] [CharP E p]

omit [Fact p.Prime] [CharP E p] in
theorem uniform_power (hs : S.Finite) (h : Pure p L S) : ∃ n : ℕ, ∀ x ∈ S, x^(p^n) ∈ L := by
  classical
  induction S,hs using Set.Finite.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert a t ha ht ih =>
    obtain ⟨n,hn⟩ := h a (mem_insert _ _)
    obtain ⟨m,hm⟩ := ih fun _ hx => h _ (mem_insert_of_mem _ hx)
    refine ⟨n+m,?_⟩
    rintro x (rfl|hx)
    · rw [pow_add,pow_mul]
      exact _root_.pow_mem hn _
    rw [add_comm,pow_add,pow_mul]
    exact _root_.pow_mem (hm _ hx) _

theorem eventual_inclusion (p : ℕ) [Fact p.Prime] [CharP E p]
    (hs : S.Finite) (hk : k ≤ L) (h : S ⊆ constants L) :
    ∃ n : ℕ, powered p n (sep (hull k S)) ≤ sep L := by
  have hp : Pure p (sep L) S := fun _ hx => constants_pure p L _ (h hx)
  obtain ⟨n,hn⟩ := uniform_power hs hp
  exact ⟨n,(show Delay p n L S from hn).powered hk⟩

theorem powered_hull_le (ha : powered p n B ≤ L)
    (hb : ∀ x ∈ S, x^(p^n) ∈ L) : powered p n (hull B S) ≤ L :=
  Subfield.map_le_iff_le_comap.mpr (hull_le (Subfield.map_le_iff_le_comap.mp ha) hb)

theorem powered_later (h : m ≤ n) : powered p n B ≤ powered p m B := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [powered_add]
  exact powered_mono (powered_le j)

theorem no_last_power (h : B ≤ hull L (powered p 1 B : Set E)) (n : ℕ) :
    B ≤ hull L (powered p n B : Set E) := by
  induction n with
  | zero => rw [powered_zero]; exact fun _ hx => subset_hull hx
  | succ n ih =>
    refine ih.trans (hull_le base_le_hull ?_)
    have hn := powered_mono (p := p) (n := n) h
    refine fun x hx => powered_hull_le ((powered_le n).trans base_le_hull) ?_ (hn hx)
    intro y hy
    rw [powered_add]
    exact subset_hull (Subfield.mem_map.mpr ⟨y,hy,rfl⟩)

end Pythagorean.Faces

