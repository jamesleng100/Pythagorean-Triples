import Pythagorean.CodeRead

/-!
# One component event works in all positions

Every component has the original marginal in each position.
A positive set of base points carrying a type therefore suffices
to test an indicated coordinate. Its two partners witness the very
same type at the other positions. This needs no transport theorem.
-/

noncomputable section

namespace Pythagorean.Codes

open Components Cross MeasureTheory ProbabilityTheory Filter Sating Successive TopologicalSpace
open scoped ENNReal

variable {A : System} {P : Ultrafilter Five}

variable [Nonempty A.X]

namespace Catalogue

variable (F : Catalogue A P)


structure Typical (y : Three A.X) : Prop where
  accurate : F.Accurate y
  covers : ∀ t, Ready A P y t → ∃ n, F.read Components.Order.natural n y = t
  preserves : ∀ t, Ready A P y t → F.Preserved y t
  common : ∀ t, Ready A P y t → ∀ i : Position, F.common (i.view y) (i.view t)

theorem typical (hs : Cube.Structure) (hp : (P : Filter Five) ≤ five) (hc : A.Sated P) :
    ∀ᵐ y ∂(A.triple P).law, F.Typical y := by
  obtain ⟨L,hl⟩ := F.list_common hs hp hc
  filter_upwards [F.available_iff hs hp,(F.covers Components.Order.natural).2,
    F.match_types hs hp hc,F.on_list hs hp hc hl] with y hy hh ht hv
  exact ⟨hy,hh,ht,fun t h i => (hv t h i).1⟩

theorem type_witness {L : ℕ → A.X → Name} {τ : Tag A P} (hτ : τ ∈ F.types L) :
    ¬ ∀ᵐ x ∂A.μ, ¬ (∃ c, F.common x c ∧ F.tag x c = τ) := by
  obtain ⟨n,hn⟩ := Set.mem_iUnion.mp hτ
  intro h
  have he : ∀ᵐ x ∂A.μ, ¬ (F.common x (L n x) ∧ F.tag x (L n x) = τ) :=
    h.mono fun x hx h' => hx ⟨L n x,h'⟩
  have hz : A.μ {x | F.common x (L n x) ∧ F.tag x (L n x) = τ} = 0 := by
    simpa only [ae_iff,not_not] using he
  exact (ne_of_gt hn) hz

theorem active_iff {τ : Tag A P} {d : Three A.X} {p : Prop} (a : Components.Order)
    (hi : MeasurePreserving a.i.view (column A P d) A.μ)
    (hτ : ¬ ∀ᵐ x ∂A.μ, ¬ (∃ c, F.common x c ∧ F.tag x c = τ))
    (ht : ∀ᵐ z ∂column A P d, F.Typical z)
    (he : ∀ᵐ z ∂column A P d, F.memberTest τ a z p) : F.active τ d ↔ p := by
  constructor
  · intro hh
    obtain ⟨z,hz,h₁,h₂⟩ := meet_positive hh (ht.and he)
    obtain ⟨t,h,hg⟩ := (F.carries_iff h₁.covers τ).mp hz
    have hv : F.tag (a.i.view z) (a.i.view t) = τ :=
      ((h₁.preserves t h).2 a.i .first).trans hg
    exact (h₂ _ (h₁.common t h a.i) hv).mp ((F.all_orders h₁.accurate a _).mpr ⟨t,h,rfl⟩)
  intro hp hn
  apply hτ
  refine transfer_ae hi ?_
  filter_upwards [ht,he,hn] with z hz hm hh
  rintro ⟨c,hc,hg⟩
  obtain ⟨t,h,rfl⟩ := (F.all_orders hz.accurate a c).mp ((hm c hc hg).mpr hp)
  apply hh
  exact (F.carries_iff hz.covers τ).mpr ⟨t,h,((hz.preserves t h).2 .first a.i).trans hg⟩

theorem membership (hs : Cube.Structure) (hp : (P : Filter Five) ≤ five) (hc : A.Sated P)
    {L : ℕ → A.X → Name} (hl : F.Lists L) {τ : Tag A P} (hτ : τ ∈ F.types L)
    (a : Components.Order) :
    ∀ᵐ d ∂(A.triple P).law, ∀ᵐ z ∂column A P d, F.memberTest τ a z (F.active τ d) := by
  have hw := F.type_witness hτ
  obtain ⟨v,⟨e,_,he⟩,_⟩ := meet_positive hw (Eventually.of_forall fun _ => trivial)
  have ht : ∀ᵐ d ∂(A.triple P).law, ∀ᵐ z ∂column A P d, F.Typical z :=
    passes (invariants_le (Components.action A P)) (F.typical hs hp hc)
  have hh := F.component_membership hs hp hc hl a v e
  rw [he] at hh
  filter_upwards [good_components A hs hp,ht,hh] with d hd hv hu
  rw [F.active_iff a (hd.marginal a.i) hw hv hu]
  exact hu

end Catalogue
end Pythagorean.Codes

