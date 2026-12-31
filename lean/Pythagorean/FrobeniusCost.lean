import Pythagorean.DegreeFrobenius
import Pythagorean.SeparableHull

/-!
# Composing bounds on the number of Frobenius powers needed for separability
-/

noncomputable section

namespace Pythagorean.Faces

open Set

variable {E : Type} [Field E] {B L H : Subfield E} {S T U : Set E} {p m n : ℕ}

def Delay (p n : ℕ) (L : Subfield E) (S : Set E) :=
  ∀ x ∈ S, x^(p^n) ∈ sep L

theorem Delay.of_bounded [Fact p.Prime] [CharP L p]
    (h : ∀ x ∈ S, Bounded L x n) : Delay p n L S :=
  fun x hx => mem_sep.mpr ((h x hx).frobenius p)

theorem Delay.mono (h : Delay p n L S) (hl : L ≤ H) : Delay p n H S :=
  fun _ hx => sep_mono hl (h _ hx)

theorem Delay.later (h : Delay p n L S) (hn : n ≤ m) : Delay p m L S := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  intro x hx
  rw [pow_add,pow_mul]
  exact _root_.pow_mem (h x hx) _

theorem Delay.union (h : Delay p n L S) (ht : Delay p n L T) : Delay p n L (S ∪ T) :=
  fun x hx => hx.elim (h x) (ht x)

theorem Delay.inside (h : S ⊆ L) : Delay p n L S :=
  fun _ hx => le_sep L (_root_.pow_mem (h hx) _)

theorem Delay.restrict (h : Delay p n L S) (ht : T ⊆ S) : Delay p n L T :=
  fun _ hx => h _ (ht hx)

variable [Fact p.Prime] [CharP E p]

theorem Delay.after_adjoining (h : Delay p n H S) (hl : L ≤ H) :
    Delay p n H (hull L S) := by
  have hb : L ≤ (sep H).comap (iterateFrobenius E p n) :=
    fun _ hx => le_sep H (_root_.pow_mem (hl hx) _)
  have hs : S ⊆ (sep H).comap (iterateFrobenius E p n) := fun _ hx => h _ hx
  exact fun _ hx => (hull_le hb hs) hx

theorem Delay.trans (hs : Delay p n L S) (hl : Delay p m H L) :
    Delay p (n+m) H S := by
  intro x hx
  rw [pow_add,pow_mul]
  exact sep_trans le_rfl (map_sep (L := sep H) (iterateFrobenius E p m)
    (fun _ h => hl _ h) (hs x hx))

theorem Delay.compose (hs : Delay p n (hull L T) S) (ht : Delay p m L T) :
    Delay p (n+m) L S :=
  hs.trans (ht.after_adjoining le_rfl)

end Pythagorean.Faces

