import Pythagorean.MissingBlocks

/-!
# One of the probe evaluations can be recovered without the selected side
-/

noncomputable section

namespace Pythagorean.Faces

open Filter Set Function

variable {X Y K : Type} [Field K] {A : Set X} {S : Set (X → K)} {T : Set (Y → K)}
  {f : X → K} {g : Y → K}

theorem Determination.rename (h : Determination A S f) (π : Y → X) {B : Set Y}
    (hb : MapsTo π B A) (hg : f ∘ π = g)
    (ht : ∀ u ∈ S, u ∘ π ∈ T) : Determination B T g := by
  subst g
  intro Z P ρ he H hh
  exact h P (π ∘ ρ) (he.mono fun _ hy => hb hy) H fun u hu => hh _ (ht u hu)

theorem Determination.descend [Nonempty X] (h : Determination A S f) (π : X → Y)
    (hg : f = g ∘ π) (ht : ∀ u ∈ S, ∃ v ∈ T, u = v ∘ π) :
    Determination (π '' A) T g := by
  classical
  subst f
  intro Z P ρ he H hh
  have hx (z : Z) : ∃ x : X, ρ z ∈ π '' A → x ∈ A ∧ π x = ρ z := by
    by_cases h₁ : ρ z ∈ π '' A
    · obtain ⟨x,ha,hπ⟩ := h₁
      exact ⟨x,fun _ => ⟨ha,hπ⟩⟩
    exact ⟨Classical.arbitrary _,fun h₂ => (h₁ h₂).elim⟩
  choose σ hσ using hx
  have hs (v : Y → K) : sampleMap P (v ∘ ρ) = sampleMap P ((v ∘ π) ∘ σ) :=
    Germ.coe_eq.mpr (he.mono fun z hz => congrArg v (hσ z hz).2.symm)
  rw [hs]
  apply h P σ (he.mono fun z hz => (hσ z hz).1) H
  intro u hu
  obtain ⟨v,hv,rfl⟩ := ht u hu
  rw [← hs]
  exact hh _ hv

variable {d s : ℕ} {η : D →* Kˣ} {w : Presentation (Variables d) K η}
  {Q : Ultrafilter X} {i : Fin d}

def aside (w : Presentation (Variables d) K η) (i : Fin d)
    (σ : Option (Fin s) → X → Sample (Variables d)) : Set (X → K) :=
  {u | ∃ j, ∃ f ∈ w.S, ¬ Omits (some i) f ∧ f ∘ σ j = u}

theorem probe_dependence (hs : s = w.S.ncard) (σ : Option (Fin s) → X → Sample (Variables d))
    (he : ∀ j, ∀ᶠ x in (Q : Filter X), σ j x ∈ w.E)
    (hi : ∀ j (f : Sample (Variables d) → K), Omits (some i) f → f ∘ σ j = f ∘ σ none) :
    ∃ j, ∃ A ∈ Q, Determination A (aside w i σ ∪ outputs η σ '' {j}ᶜ) (outputs η σ j) := by
  letI : Fintype w.S := w.finite.fintype
  let G := fun f : w.S => f.val ∘ σ none
  let B := Generated Q (aside w i σ)
  have hx : range (sampleMap Q ∘ outputs η σ) ⊆ acl B (range (sampleMap Q ∘ G)) := by
    rintro _ ⟨j,rfl⟩
    apply Determination.eval_acl w.law Q (σ j) (he j)
    intro f hf
    by_cases hh : Omits (some i) f
    · rw [hi j f hh]
      exact subset_acl ⟨(⟨f,hf⟩ : w.S),rfl⟩
    exact mem_acl_base (mem_generated Q ⟨j,f,hf,hh,rfl⟩)
  have hc : Fintype.card w.S < Fintype.card (Option (Fin s)) := by
    rw [Fintype.card_option,Fintype.card_fin,← Nat.card_eq_fintype_card,
      Nat.card_coe_set_eq,hs]
    omega
  obtain ⟨j,hj⟩ := FreeValues.enough hc hx
  rw [Set.image_comp] at hj
  obtain ⟨U,hu,V,_,hv,hd⟩ := determination_of_acl hj
  exact ⟨j,U,hu,fun P π ha H hH => hd P π ha H fun _ h' => hH _ (hv h')⟩

end Pythagorean.Faces

