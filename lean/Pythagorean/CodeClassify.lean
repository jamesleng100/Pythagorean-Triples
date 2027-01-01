import Pythagorean.CodeTypes

/-!
# Classifying every name that occurs with positive probability
-/

noncomputable section

namespace Pythagorean.Codes

open Components Cross MeasureTheory ProbabilityTheory Filter Sating Successive TopologicalSpace
open scoped ENNReal

variable {A : System} {P : Ultrafilter Five}

variable [Nonempty A.X]

namespace Catalogue

variable (F : Catalogue A P)


theorem given_on_state {x x' : A.X} (he : state A x = state A x') (i : Position) (d : Three A.X) :
    given A P i (d,x) = given A P i (d,x') := by
  apply Components.ext
  intro R hR
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  have hv (z : A.X) : (given A P i (d,z)).real R =
      ∫ v, (sliceLaw (column A P) i (d,v)).real R ∂state A z :=
    posterior_value (column A P) A.μ A.closed.1 i d z (sample_meas hR)
  exact (hv x).trans (by rw [he]; exact (hv x').symm)

theorem tag_on_state {x x' : A.X} (he : state A x = state A x') (c : Name) :
    F.tag x c = F.tag x' c ∧ (F.settled x c ↔ F.settled x' c) := by
  have h₁ (a : Components.Order) (d : Three A.X) : F.belongs a x c d = F.belongs a x' c d := by
    unfold belongs
    rw [given_on_state he]
  have h₂ (a : Components.Order) (d : Three A.X) : F.missing a x c d = F.missing a x' c d := by
    unfold missing
    rw [given_on_state he]
  exact ⟨F.tag_eq_iff.mpr (fun a => Eventually.of_forall fun d => iff_of_eq (h₁ a d)),
    by simp only [settled,h₁,h₂]⟩

theorem common_types (hs : Cube.Structure) (hp : (P : Filter Five) ≤ five)
    (hc : A.Sated P) {L : ℕ → A.X → Name} (hl : F.Lists L) :
    ∀ᵐ x ∂A.μ, ∀ c, F.common x c → F.settled x c ∧ F.tag x c ∈ F.types L := by
  have hy : ∀ᵐ y ∂(A.triple P).law, F.Accurate y := F.available_iff hs hp
  have he (i : Position) := draw A.closed.1 (i.marginal (A.triple P))
    (hy.and (F.types_on_matches hs hp hc hl))
  filter_upwards [ae_all_iff.mpr he,ae_all_iff.mpr (same_state A P)] with x hx hz c h
  obtain ⟨a,ha⟩ := h
  obtain ⟨y,hy',⟨h₁,h₂⟩,h₃⟩ := meet_positive ha ((hx a.i).and (hz a.i))
  obtain ⟨t,ht,rfl⟩ := (F.all_orders h₁ a c).mp hy'
  obtain ⟨ht',hm⟩ := h₂ t ht a.i
  have hv := F.tag_on_state (x := a.i.view y) (x' := x) h₃ (a.i.view t)
  exact ⟨hv.2.mp ht',hv.1 ▸ hm⟩

theorem classification (hs : Cube.Structure) (hp : (P : Filter Five) ≤ five)
    (hc : A.Sated P) :
    ∃ S : Set (Tag A P), S.Countable ∧
      (∀ᵐ x ∂A.μ, ∀ c, F.common x c → F.settled x c ∧ F.tag x c ∈ S) ∧
      ∀ᵐ y ∂(A.triple P).law, ∀ t, Ready A P y t → F.Preserved y t := by
  obtain ⟨L,hl⟩ := F.list_common hs hp hc
  exact ⟨F.types L,F.types_countable hl,F.common_types hs hp hc hl,F.match_types hs hp hc⟩

end Catalogue
end Pythagorean.Codes

