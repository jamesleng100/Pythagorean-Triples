import Pythagorean.CodeTag
import Pythagorean.CodeTurn
import Pythagorean.CodeList

/-!
# A weighted match carries a single membership type
-/

noncomputable section

namespace Pythagorean.Codes

open Components Cross MeasureTheory ProbabilityTheory Filter Sating Successive TopologicalSpace
open scoped ENNReal

variable {A : System} {P : Ultrafilter Five}

variable [Nonempty A.X]

namespace Catalogue

variable (F : Catalogue A P)


theorem matches_iff {y : Three A.X} {t : Tuple} {d : Three A.X} {a : Components.Order}
    (h : F.verdict a y t d) :
    (∀ i : Position, F.belongs a (i.view y) (i.view t) d) ∨
      (∀ i : Position, F.missing a (i.view y) (i.view t) d) := by
  rcases h with ⟨hl,hm,hr⟩|⟨hl,hm,hr⟩
  · left
    intro i
    cases i
    · exact hl
    · exact hm
    exact hr
  right
  intro i
  cases i
  · exact hl
  · exact hm
  exact hr

def Preserved (y : Three A.X) (t : Tuple) : Prop :=
  (∀ i : Position, F.settled (i.view y) (i.view t)) ∧
    ∀ i j : Position, F.tag (i.view y) (i.view t) = F.tag (j.view y) (j.view t)

theorem match_types (hs : Cube.Structure) (hp : (P : Filter Five) ≤ five) (hc : A.Sated P) :
    ∀ᵐ y ∂(A.triple P).law, ∀ t, Ready A P y t → F.Preserved y t := by
  filter_upwards [F.verdict_on_matches hs hp hc] with y hy t ht
  constructor
  · intro i a
    filter_upwards [hy t ht a] with d hd
    exact (F.matches_iff hd).imp (fun h => h i) (fun h => h i)
  intro i j
  apply F.tag_eq_iff.mpr
  intro a
  filter_upwards [hy t ht a] with d hd
  rcases F.matches_iff hd with h|h
  · exact iff_of_true (h i) (h j)
  exact iff_of_false (F.not_both (h i)) (F.not_both (h j))

theorem all_orders {y : Three A.X} (hy : F.Accurate y) (a : Components.Order) (c : Name) :
    F.available a y c ↔ ∃ t, Ready A P y t ∧ a.i.view t = c := by
  constructor
  · rintro ⟨n,hn,rfl⟩
    obtain ⟨t,ht,he⟩ := hn.natural
    exact ⟨t,ht,congrArg Prod.fst he⟩
  rintro ⟨t,ht,rfl⟩
  exact (hy a _).mpr ⟨(ht.reorder a).1,(ht.reorder a).matched.exact_first⟩

theorem on_list (hs : Cube.Structure) (hp : (P : Filter Five) ≤ five) (hc : A.Sated P)
    {L : ℕ → A.X → Name} (hl : F.Lists L) :
    ∀ᵐ y ∂(A.triple P).law, ∀ t, Ready A P y t → ∀ i : Position,
      F.common (i.view y) (i.view t) ∧ ∃ n, L n (i.view y) = i.view t := by
  filter_upwards [F.all_listed hs hp hc hl] with y hy t ht i
  have h := ht.reorder (leading i)
  have he := hy (leading i) (Codes.reorder (leading i) t).1 h.1 h.matched.exact_first
  simpa only [Codes.reorder,leading_i] using he

end Catalogue
end Pythagorean.Codes

