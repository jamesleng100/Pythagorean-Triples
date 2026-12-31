import Pythagorean.PlaceTransport
import Pythagorean.ComplexPlace

/-!
# A countable algebra suffices for each instance of the characteristic-zero problem
-/

noncomputable section

namespace Pythagorean.Commuting

open Set Labels

variable {S ι : Type} [CommRing S] [Algebra ℚ S] {f : D → Sˣ}
  {a b c : S} {E : Set Param} {u : ι → Weights} {P : Ultrafilter ι}

theorem countable_data (f : D → Sˣ) (a b c : S) :
    ∃ A : Subalgebra ℚ S, Countable A ∧ a ∈ A ∧ b ∈ A ∧ c ∈ A ∧
      ∃ g : D → Aˣ, place A.val.toRingHom ∘ g = f := by
  let s : Set S := insert a (insert b (insert c
    (range (fun q => (f q : S)) ∪ range (fun q => ((f q)⁻¹ : Sˣ).val))))
  have hs : s.Countable :=
    (((countable_range _).union (countable_range _)).insert _ |>.insert _).insert _
  let A := Algebra.adjoin ℚ s
  have h : s ⊆ A := Algebra.subset_adjoin
  refine ⟨A,countable_algebra hs,h (by simp [s]),h (by simp [s]),h (by simp [s]),?_⟩
  let g : D → Aˣ := fun q => {
    val := ⟨(f q:S),h (by simp only [s,mem_insert_iff]; exact .inr (.inr (.inr (.inl ⟨q,rfl⟩))))⟩
    inv := ⟨((f q)⁻¹:Sˣ).val,h (by
      simp only [s,mem_insert_iff]; exact .inr (.inr (.inr (.inr ⟨q,rfl⟩))))⟩
    val_inv := Subtype.ext (f q).val_inv
    inv_val := Subtype.ext (f q).inv_val
  }
  exact ⟨g,funext fun q => Units.ext rfl⟩

def ComplexScalar (u : ι → Weights) (P : Ultrafilter ι) : Prop :=
  ∀ (f : D → ℂˣ), FiniteDefect f → ∀ a b c, a ≠ 0 → b ≠ 0 → c ≠ 0 →
    ∀ E, Row f E a b c → (¬ Rare u P E) → Classified f

theorem complex_scalar (hc : ComplexScalar u P) : ScalarProblem square u P := by
  intro R _ _ _ f hd a b c ha hb hc' E h he
  suffices Classified f from this.imp_right fun hh => ⟨square_law,hh⟩
  obtain ⟨A,hA,ha',hb',hc'',g,rfl⟩ := countable_data f a b c
  let x : A := ⟨a,ha'⟩
  let y : A := ⟨b,hb'⟩
  let z : A := ⟨c,hc''⟩
  have hx : x ≠ 0 := fun H => ha (congrArg Subtype.val H)
  have hy : y ≠ 0 := fun H => hb (congrArg Subtype.val H)
  have hz : z ≠ 0 := fun H => hc' (congrArg Subtype.val H)
  have hi : Function.Injective A.val.toRingHom := fun _ _ he => Subtype.ext he
  have hr : Row g E x y z := (map_row hi).mp h
  obtain ⟨φ,hφ⟩ := domain_place A
  have hn (v : A) (hv : v ≠ 0) : φ v ≠ 0 := fun h => hv (hφ (h.trans (map_zero φ).symm))
  exact (classify_iff hi).mpr ((classify_iff hφ).mp
    (hc _ ((place_defect hφ).mpr ((place_defect hi).mp hd)) _ _ _ (hn x hx) (hn y hy) (hn z hz)
      _ ((map_row hφ).mpr hr) he))

end Pythagorean.Commuting

