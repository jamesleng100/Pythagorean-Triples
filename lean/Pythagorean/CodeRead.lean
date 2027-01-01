import Pythagorean.CodeCondition

/-!
# Actual membership for a fixed type

The event in the component variable is chosen intrinsically as
positive probability of a match of that type. It is measurable
even if the type has no realization.
-/

noncomputable section

namespace Pythagorean.Codes

open Components Cross MeasureTheory ProbabilityTheory Filter Sating Successive TopologicalSpace
open scoped ENNReal

variable {A : System} {P : Ultrafilter Five}

variable [Nonempty A.X]

namespace Catalogue

variable (F : Catalogue A P)


def memberTest (τ : Tag A P) (a : Components.Order) (z : Three A.X) (p : Prop) : Prop :=
  ∀ c, F.common (a.i.view z) c → F.tag (a.i.view z) c = τ → (F.available a z c ↔ p)

theorem component_membership (hs : Cube.Structure) (hp : (P : Filter Five) ≤ five)
    (hc : A.Sated P) {L : ℕ → A.X → Name} (hl : F.Lists L)
    (a : Components.Order) (v : A.X) (e : Name) :
    ∀ᵐ d ∂(A.triple P).law, ∀ᵐ z ∂column A P d,
      F.memberTest (F.tag v e) a z (F.belongs a v e d) := by
  have hm (n : ℕ) : Measurable (L n) := (hl.1 n).mono A.closed.1 le_rfl
  filter_upwards [good_components A hs hp,ae_all_iff.mpr fun n => F.section_decision a v e (hm n)]
    with d hd he
  have hi := hd.marginal a.i
  have ht (n : ℕ) := F.reassemble_decision a hi (hl.1 n) (he n)
  filter_upwards [hi.quasiMeasurePreserving.ae hl.2,
    hi.quasiMeasurePreserving.ae (F.common_types hs hp hc hl),ae_all_iff.mpr ht] with z hz hy h c h₁ h₂
  obtain ⟨n,hn⟩ := hz c h₁
  subst c
  exact h n (hy _ h₁).1 h₂

def carries (τ : Tag A P) (y : Three A.X) : Prop :=
  ∃ n, Ready A P y (F.read Components.Order.natural n y) ∧
    F.tag (left y) (F.read Components.Order.natural n y).1 = τ

theorem carries_meas (τ : Tag A P) : MeasurableSet {y | F.carries τ y} := by
  unfold carries
  exact some_meas fun n => (F.legal_meas Components.Order.natural n).inter
    (F.tag_single (view_meas .first) (F.measurable Components.Order.natural n).fst τ)

theorem carries_iff {y : Three A.X}
    (hy : ∀ t, Ready A P y t → ∃ n, F.read Components.Order.natural n y = t) (τ : Tag A P) :
    F.carries τ y ↔ ∃ t, Ready A P y t ∧ F.tag (left y) t.1 = τ := by
  constructor
  · rintro ⟨n,hn,he⟩
    exact ⟨_,hn,he⟩
  rintro ⟨t,ht,he⟩
  obtain ⟨n,hn⟩ := hy t ht
  exact ⟨n,by rw [hn]; exact ht,by rw [hn]; exact he⟩

def active (τ : Tag A P) (d : Three A.X) : Prop :=
  ¬ ∀ᵐ y ∂column A P d, ¬ F.carries τ y

theorem active_meas (τ : Tag A P) : MeasurableSet {d | F.active τ d} :=
  (ae_meas (ν := column A P) (column A P).measurable (p := fun _ y => ¬ F.carries τ y)
    (measurable_snd (F.carries_meas τ).compl)).compl

end Catalogue
end Pythagorean.Codes

