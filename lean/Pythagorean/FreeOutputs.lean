import Pythagorean.FreezeSample
import Pythagorean.RankReversal

/-!
# Independence of the output list and algebraic recovery of the top face
-/

noncomputable section

namespace Pythagorean.Faces

open Set Filter

variable {d : ℕ} {X K J : Type} [Field K] {η : D →* Kˣ}
  {w : Presentation (Variables d) K η} {P : Ultrafilter X} {S : Set (X → K)}
  {π : J → X → Sample (Variables d)}

def outputs (η : D →* Kˣ) (π : J → X → Sample (Variables d)) (j : J) := sumValue η ∘ π j

theorem Least.free_outputs [Fintype J] (hw : Least w) (hc : Fintype.card J = w.topList.ncard)
    (h : ∀ j, CanFreeze P (π j) S (outputs η π '' {j}ᶜ)) :
    FreeValues (Generated P S) (sampleMap P ∘ outputs η π) := by
  intro j hj
  rw [Set.image_comp] at hj
  have ht := hw.freeze_bound (h j) ((Set.toFinite _).image _) hj
  have hs : w.topList.ncard ≤ ({j}ᶜ : Set J).ncard :=
    ht.trans (ncard_image_le (Set.toFinite _))
  rw [ncard_compl,ncard_singleton,Nat.card_eq_fintype_card,hc] at hs
  have hp := Fintype.card_pos_iff.mpr (⟨j⟩ : Nonempty J)
  omega

def inputs (w : Presentation (Variables d) K η) (σ : X → Sample (Variables d))
    (f : w.topList) : X → K := f.val ∘ σ

theorem Presentation.output_over (w : Presentation (Variables d) K η)
    {σ : X → Sample (Variables d)} (he : ∀ᶠ x in (P : Filter X), σ x ∈ w.E)
    {B : Subfield (Values P K)} {T : Set (Values P K)}
    (hf : ∀ f : w.topList, sampleMap P (inputs w σ f) ∈ acl B T)
    (hg : ∀ f ∈ w.S, f ∈ Sides d K → sampleMap P (f ∘ σ) ∈ acl B T) :
    sampleMap P (sumValue η ∘ σ) ∈ acl B T := by
  refine Determination.eval_acl w.law P σ he B T ?_
  intro f h
  by_cases hn : ∃ i, Omits (some i) f
  · exact hg f h hn
  exact hf ⟨f,h,hn⟩

theorem Least.reverse_outputs [Fintype J] (hw : Least w)
    (hc : Fintype.card J = w.topList.ncard)
    (h : ∀ j, CanFreeze P (π j) S (outputs η π '' {j}ᶜ))
    (he : ∀ j, ∀ᶠ x in (P : Filter X), π j x ∈ w.E)
    (hg : ∀ j f, f ∈ w.S → f ∈ Sides d K → f ∘ π j ∈ S)
    (σ : X → Sample (Variables d))
    (hf : ∀ j f, inputs w (π j) f = inputs w σ f) :
    range (sampleMap P ∘ inputs w σ) ⊆
      acl (Generated P S) (range (sampleMap P ∘ outputs η π)) := by
  let : Fintype w.topList := w.top_finite.fintype
  have ht : Fintype.card w.topList = Fintype.card J := by
    rw [hc,← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  apply (hw.free_outputs hc h).reverse _ ht.le
  rintro _ ⟨j,rfl⟩
  apply w.output_over (he j)
  · intro f
    rw [hf]
    exact subset_acl (mem_range_self f)
  exact fun f hf hu => mem_acl_base (mem_generated P (hg j f hf hu))

end Pythagorean.Faces

