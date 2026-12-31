import Pythagorean.PureTower

/-!
# The compositum of two algebraically closed subfields is perfect
-/

noncomputable section

namespace Pythagorean.Faces

variable {E : Type} [Field E] {A B : Subfield E} {p : ℕ}

def powered (p n : ℕ) [Fact p.Prime] [CharP E p] (A : Subfield E) :=
  A.map (iterateFrobenius E p n)

def thicken (p n : ℕ) [Fact p.Prime] [CharP E p] (A : Subfield E) :=
  A.comap (iterateFrobenius E p n)

variable [Fact p.Prime] [CharP E p]

theorem powered_le (n : ℕ) : powered p n A ≤ A := by
  intro x hx
  obtain ⟨y,hy,rfl⟩ := Subfield.mem_map.mp hx
  exact _root_.pow_mem hy _

theorem le_thicken (n : ℕ) : A ≤ thicken p n A := fun _ h => _root_.pow_mem h _

theorem powered_closed (p n : ℕ) [Fact p.Prime] [CharP E p] (A : Subfield E)
    [IsAlgClosed A] : powered p n A = A := by
  refine le_antisymm (powered_le _) ?_
  intro x hx
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq (⟨x,hx⟩ : A) (pow_pos (NeZero.pos p) n)
  refine Subfield.mem_map.mpr ⟨t,t.property,?_⟩
  exact congrArg Subtype.val ht

theorem powered_mono {n : ℕ} (h : A ≤ B) : powered p n A ≤ powered p n B := by
  intro x hx
  obtain ⟨y,hy,rfl⟩ := Subfield.mem_map.mp hx
  exact Subfield.mem_map.mpr ⟨y,h hy,rfl⟩

theorem perfect_hull (p : ℕ) [Fact p.Prime] [CharP E p] (A B : Subfield E)
    [IsAlgClosed A] [IsAlgClosed B] : PerfectField (hull A (B : Set E)) := by
  let L := hull A (B : Set E)
  have ha : A ≤ powered p 1 L := (powered_closed p 1 A).symm.le.trans (powered_mono base_le_hull)
  have hb : B ≤ powered p 1 L :=
    (powered_closed p 1 B).symm.le.trans (powered_mono fun _ h => subset_hull h)
  have hh : L ≤ powered p 1 L := hull_le ha (fun _ h => hb h)
  let : PerfectRing L p := by
    apply PerfectRing.ofSurjective
    intro x
    obtain ⟨y,hy,h⟩ := Subfield.mem_map.mp (hh x.property)
    refine ⟨⟨y,hy⟩,?_⟩
    change y^(p^1) = (x:E) at h
    rw [pow_one] at h
    exact Subtype.ext h
  exact PerfectRing.toPerfectField L p

theorem sep_perfect_hull (p : ℕ) [Fact p.Prime] [CharP E p] (A B : Subfield E)
    [IsAlgClosed A] [IsAlgClosed B] :
    sep (hull A (B : Set E)) = constants (hull A (B : Set E)) := by
  let := perfect_hull p A B
  refine le_antisymm (sep_le_constants _) ?_
  exact fun _ h => mem_sep.mpr (PerfectField.separable_of_irreducible
    (minpoly.irreducible (mem_constants.mp h).isIntegral))

end Pythagorean.Faces

