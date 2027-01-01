import Pythagorean.CodeAtoms
import Pythagorean.CodePreserve
import Pythagorean.CrossIndependence

/-!
# Countably many membership types on weighted matches

Only the independence of positions one and two is needed here.
Every match propagates the result to the third position.
-/

noncomputable section

namespace Pythagorean.Codes

open Components Cross MeasureTheory ProbabilityTheory Filter Sating Successive TopologicalSpace
open scoped ENNReal

variable {A : System} {P : Ultrafilter Five}

variable [Nonempty A.X]

namespace Catalogue

variable (F : Catalogue A P)


open Set

theorem tag_single {Y : Type} [MeasurableSpace Y] {x : Y → A.X} {c : Y → Name}
    (hx : Measurable x) (hc : Measurable c) (τ : Tag A P) :
    MeasurableSet {y | F.tag (x y) (c y) = τ} := by
  by_cases h : ∃ v e, F.tag v e = τ
  · obtain ⟨v,e,rfl⟩ := h
    exact F.tag_eq_meas hx hc measurable_const measurable_const
  have he : {y | F.tag (x y) (c y) = τ} = ∅ :=
    eq_empty_of_forall_notMem fun y hy => h ⟨x y,c y,hy⟩
  rw [he]
  exact MeasurableSet.empty

def types (L : ℕ → A.X → Name) : Set (Tag A P) :=
  ⋃ n, positiveLabels A.μ (fun x => F.common x (L n x)) (fun x => F.tag x (L n x))

variable {L : ℕ → A.X → Name}

theorem types_countable (hl : F.Lists L) : (F.types L).Countable := by
  refine countable_iUnion fun n => ?_
  have hm : Measurable (L n) := (hl.1 n).mono A.closed.1 le_rfl
  exact positive_labels_countable A.μ (F.common_meas measurable_id hm) (F.tag_single measurable_id hm)

theorem same_type_pair (hl : F.Lists L) (n m : ℕ) :
    ∀ᵐ p ∂A.μ.prod A.μ, F.common p.2 (L m p.2) →
      F.tag p.1 (L n p.1) = F.tag p.2 (L m p.2) → F.tag p.1 (L n p.1) ∈ F.types L := by
  have hm (k) : Measurable (L k) := (hl.1 k).mono A.closed.1 le_rfl
  have h : ∀ᵐ p ∂A.μ.prod A.μ, F.common p.2 (L m p.2) →
      F.tag p.1 (L n p.1) = F.tag p.2 (L m p.2) → F.tag p.1 (L n p.1) ∈
        positiveLabels A.μ (fun x => F.common x (L m x)) (fun x => F.tag x (L m x)) :=
    equal_labels_positive (F.tag_single measurable_id (hm n)) (F.common_meas measurable_id (hm m))
      (F.tag_single measurable_id (hm m))
      (F.tag_eq_meas measurable_fst ((hm n).comp measurable_fst)
        measurable_snd ((hm m).comp measurable_snd))
  filter_upwards [h] with p hp hc he
  exact mem_iUnion.mpr ⟨m,hp hc he⟩

theorem types_on_matches (hs : Cube.Structure) (hp : (P : Filter Five) ≤ five)
    (hc : A.Sated P) (hl : F.Lists L) :
    ∀ᵐ y ∂(A.triple P).law, ∀ t, Ready A P y t → ∀ i : Position,
      F.settled (i.view y) (i.view t) ∧ F.tag (i.view y) (i.view t) ∈ F.types L := by
  have hi := first_two (A.lim P) hp hs A.ergodic
  have hh := hi.quasiMeasurePreserving.ae
    (ae_all_iff.mpr fun n => ae_all_iff.mpr (F.same_type_pair hl n))
  filter_upwards [F.on_list hs hp hc hl,F.match_types hs hp hc,hh] with y hy hz ht t h i
  obtain ⟨_,n,hn⟩ := hy t h .first
  obtain ⟨h₂,m,hm⟩ := hy t h .second
  have he := hz t h
  refine ⟨he.1 i,?_⟩
  rw [he.2 i .first]
  have hu : F.common (Position.second.view y) (L m (Position.second.view y)) →
      F.tag (Position.first.view y) (L n (Position.first.view y)) =
      F.tag (Position.second.view y) (L m (Position.second.view y)) →
      F.tag (Position.first.view y) (L n (Position.first.view y)) ∈ F.types L := ht n m
  rw [hn,hm] at hu
  exact hu h₂ (he.2 .first .second)

end Catalogue
end Pythagorean.Codes

