import Pythagorean.DirectionList
import Pythagorean.LeastSubfield

/-!
# A least field of definition for a generic family of tests

Instead of stabilizing unions of supports, minimize the degree of a
field passing the tests eventually. The same least field works when
the first ambient field is enlarged. The filter can omit any finite
collection of exceptional affine planes.
-/

noncomputable section

namespace Pythagorean.Faces

open Set Filter

variable {E I : Type} [Field E] {k : Subfield E} {p : ℕ}

structure FieldTests (p : ℕ) (k : Subfield E) (I : Type) where
  f : Filter I
  A : IntermediateField k E
  H : I → IntermediateField k E
  X : I → Set E
  L : Subfield E
  U : Subfield E
  base : k ≤ L
  finite : FiniteAbove L U
  upper : U ≤ A.toSubfield
  pure : Pure p L A
  closed : sep U = U
  ac : IsAlgClosed A.toSubfield
  aux : ∀ᶠ i in f, IsAlgClosed (H i)
  disjoint : ∀ᶠ i in f, A.LinearDisjoint (H i)
  pass : ∀ᶠ i in f, X i ⊆ sep (hull U (H i : Set E))

namespace FieldTests

variable [Fact p.Prime] [CharP E p] (d : FieldTests p k I)

def Good (P : Subfield E) := ∀ᶠ i in d.f, d.X i ⊆ sep (hull P (d.H i : Set E))

theorem inter {P Q : Subfield E} {B : IntermediateField k E}
    (hp : d.L ≤ P) (hp' : P ≤ d.U)
    (hq : d.L ≤ Q) (hq' : Q ≤ B.toSubfield)
    (ha : d.A ≤ B) (hd : ∀ᶠ i in d.f, B.LinearDisjoint (d.H i))
    (hu : Pure p Q B) (hl : d.Good P) (hr : d.Good Q) : d.Good (P ⊓ Q) := by
  let := d.ac
  filter_upwards [d.aux,hd,hl,hr] with i hi h h₁ h₂
  let := hi
  have hs : d.X i ⊆ constants (hull d.A.toSubfield (d.H i : Set E)) := fun _ hx =>
    sep_le_constants _ (sep_mono (hull_mono (hp'.trans d.upper) Subset.rfl) (h₁ hx))
  exact separable_tests_inf h (fun _ h => ha h) (d.base.trans hp) (hp'.trans d.upper)
    (d.base.trans hq) hq' (d.pure.mono hp) hu (d.pure.mono (le_inf hp hq)) hs h₁ h₂

structure Least (P : Subfield E) : Prop where
  lower : d.L ≤ P
  upper : P ≤ d.U
  closed : sep P = P
  good : d.Good P
  least : ∀ (B : IntermediateField k E) (Q : Subfield E),
    d.A ≤ B → (∀ᶠ i in d.f, B.LinearDisjoint (d.H i)) →
    d.L ≤ Q → Q ≤ B.toSubfield → Pure p Q B → sep Q = Q → d.Good Q → P ≤ Q

theorem exists_least : ∃ P, d.Least P := by
  let R := fun P => sep P = P ∧ d.Good P
  have he : ∀ P Q, d.L ≤ P → d.L ≤ Q → P ≤ d.U → Q ≤ d.U → R P → R Q → R (P ⊓ Q) := by
    intro P Q hp hq hp' hq' hr hs
    exact ⟨separable_inf hr.1 hs.1,d.inter hp hp' hq (hq'.trans d.upper) le_rfl
      d.disjoint (d.pure.mono hq) hr.2 hs.2⟩
  obtain ⟨P,hp,hp',h₁,hmin⟩ := d.finite.least R ⟨d.closed,d.pass⟩ he
  refine ⟨P,hp,hp',h₁.1,h₁.2,?_⟩
  intro B Q ha hd hq hq' hu hc hg
  exact (hmin _ (le_inf hp hq) (inf_le_left.trans hp')
    ⟨separable_inf h₁.1 hc,d.inter hp hp' hq hq' ha hd hu h₁.2 hg⟩).trans inf_le_right

end FieldTests

end Pythagorean.Faces

