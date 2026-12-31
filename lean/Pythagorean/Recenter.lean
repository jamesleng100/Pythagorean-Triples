import Pythagorean.ProbePositions

/-!
# One more side can be eliminated on the recentered family
-/

noncomputable section

namespace Pythagorean.Faces.Expand

open Set Function Filter

variable {d s : ℕ} {K : Type} [Field K] {η : D →* Kˣ}
    {w : Presentation (Variables d) K η} {E : Set (Probe d s)}
    {I : Finset (Fin d)} {i : Fin d} {j : Option (Fin s)}
    {A : Set (Sample (Expanded d s))}

def conditions (E : Set (Probe d s)) (i : Fin d) :=
  {x | ∀ j k, corner i j k x ∈ E}

theorem place_in (hh : A ⊆ conditions E i) (j : Option (Fin s)) : MapsTo (place i j) A E :=
  fun x hx => (corner_same i j x) ▸ (hh hx j j)

theorem remap {f : Sample (Expanded d s) → K}
    (hf : f ∈ aside w i (positions i) ∪ outputs η (positions i) '' {j}ᶜ) :
    ∃ g ∈ Probe.retained w s i, f = g ∘ recenter i j := by
  rcases hf with ⟨k,u,hu,hn,rfl⟩|⟨k,hk,rfl⟩
  · obtain ⟨l,rfl⟩ := (rotate j).surjective k
    exact ⟨u ∘ Probe.places i l,Or.inl ⟨l,u,hu,hn,rfl⟩,
      funext fun x => congrArg u (hit_others i j x l).symm⟩
  obtain ⟨l,rfl⟩ := (rotate j).surjective k
  cases l with
  | none =>
    have hh : rotate j none = j := Equiv.swap_apply_right j none
    exact (hk hh).elim
  | some l =>
    exact ⟨sumValue η ∘ Probe.test i l,Or.inr ⟨l,rfl⟩,
      funext fun x => congrArg (sumValue η) (hit_probe i j x l).symm⟩

theorem add_row (h : Probed w E I) (hi : i ∉ I) (hh : A ⊆ conditions E i)
    (hd : Determination A (aside w i (positions i) ∪ outputs η (positions i) '' {j}ᶜ)
      (outputs η (positions i) j)) :
    Probed w (recenter i j '' A) (insert i I) := by
  have ho := h.transport (place i j) (recenter i j) (place_in hh j) (hit_main i j)
    (fun k hk x => keep i j x (fun he => hi (he ▸ hk)))
  refine ⟨ho.main,?_,?_,?_⟩
  · intro k hk
    rcases Finset.mem_insert.mp hk with rfl|h'
    · rintro _ ⟨x,hx,rfl⟩ l
      rw [hit_probe]
      exact h.main _ (place_in hh _ hx)
    exact ho.test k h'
  · intro k hk
    rcases Finset.mem_insert.mp hk with rfl|h'
    · rintro _ ⟨x,hx,rfl⟩ l
      rw [hit_slide]
      exact h.main _ (hh hx _ _)
    exact ho.slide k h'
  intro k hk
  rcases Finset.mem_insert.mp hk with rfl|h'
  · exact Determination.descend (g := sumValue η ∘ Probe.main) hd (recenter _ j) rfl
      (fun _ h' => remap h')
  exact ho.law k h'

theorem obtain_row {Q : Ultrafilter (Sample (Expanded d s))}
    (hs : s = w.S.ncard) (h : Probed w E I) (hi : i ∉ I) (hc : conditions E i ∈ Q) :
    ∃ j, ∃ U ∈ Q, Probed w (recenter i j '' U) (insert i I) := by
  have he (l : Option (Fin s)) : ∀ᶠ x in (Q : Filter (Sample (Expanded d s))), positions i l x ∈ w.E :=
    (show ∀ᶠ x in (Q : Filter (Sample (Expanded d s))), x ∈ conditions E i from hc).mono
      fun _ hx => h.main _ (place_in (Subset.refl _) l hx)
  obtain ⟨j,U,hu,hd⟩ := probe_dependence hs (positions i) he (independent_of_place i)
  exact ⟨j,_,inter_mem hu hc,add_row h hi inter_subset_right
    (Determination.restrict hd inter_subset_left)⟩

end Pythagorean.Faces.Expand

