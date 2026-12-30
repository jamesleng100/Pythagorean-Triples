import Pythagorean.Absorption

/-!
# Reduction to an exact relation with one common invariant core
-/

noncomputable section

namespace Pythagorean.Labels

open Set Filter

variable {A H Λ ι : Type} [AddCommGroup A] [Group H] [CommGroup Λ]
  {σ : H →* Λ} {γ δ : D → Λ} {R : H →* AddAut A} {L : Finset H}
  {u : ι → Weights} {P : Ultrafilter ι} {x z t : A}

theorem Near.singleton {q : D} {g : H} : Near σ δ {1} q g ↔ σ g = δ q := by
  simp [Near]

structure CommonCore (σ : H →* Λ) (δ : D → Λ) (R : H →* AddAut A)
    (x z t : A) : Prop where
  first : kernelCore σ R x = kernelCore σ R t
  second : kernelCore σ R z = kernelCore σ R t
  fixed : FixesCore σ δ R t

theorem Aligned.common {g j : H} {p : Param} (ha : Aligned σ R g j x z t)
    (hg : σ g = δ (legOne p)) (hj : σ j = δ (legTwo p))
    (hf : FixesCore σ δ R x) : CommonCore σ δ R x z t := by
  have h := ha.cores
  have he := (hf _ g hg).symm.trans h.1
  have ht : FixesCore σ δ R t := by
    intro q k hk
    rw [← he]
    exact hf _ _ hk
  refine ⟨he,?_,ht⟩
  calc
    _ = conjugate j⁻¹ (conjugate j (kernelCore σ R z)) := (conjugate_inv _ _).symm
    _ = conjugate j⁻¹ (conjugate j (kernelCore σ R t)) :=
      congrArg (conjugate j⁻¹) (h.2.trans (ht _ _ hj).symm)
    _ = _ := conjugate_inv _ _

theorem Surviving.common_core [Countable Λ] (hs : Surviving σ γ R u P L x z t)
    (he : Escape σ γ R u P) (hk : SmallKernel σ R) (ha : AtomProblem u P) :
    ∃ (δ : D → Λ) (a b : H), FiniteChange γ δ ∧ Escape σ δ R u P ∧
      Surviving σ δ R u P {1} (R a x) (R b z) t ∧ CommonCore σ δ R (R a x) (R b z) t := by
  obtain ⟨δ,hδ,hf⟩ := hs.correct he hk ha
  obtain ⟨a,b,h⟩ := hs.absorb he hk hδ
  refine ⟨δ,a,b,hδ,he.change hδ,?_,?_⟩
  · intro hr
    apply h
    apply hr.mono
    rintro p ⟨g,j,hg,hj,hh,_⟩
    exact ⟨g,j,hg,hj,hh⟩
  · have hne : (alignedRelation σ δ R {1} (R a x) (R b z) t).Nonempty := by
      by_contra hn
      exact h ((Rare.empty u P).mono fun p hp => (hn ⟨p,hp⟩).elim)
    obtain ⟨p,g,j,hg,hj,_,hc⟩ := hne
    exact hc.common (p := p) (Near.singleton.mp hg) (Near.singleton.mp hj) (hf.translated a)

end Pythagorean.Labels
