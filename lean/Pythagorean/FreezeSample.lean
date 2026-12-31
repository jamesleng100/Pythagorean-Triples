import Pythagorean.SampleClosure
import Pythagorean.WidthBound
import Pythagorean.FreezeCube

/-!
# Testing an algebraic dependence after fixing some variables

Each event of the sample is allowed a different choice of fixed
parameters. An identity for the reconstructed tuple is required
only on the retained subset, which may lie in a proper sublattice.
-/

noncomputable section

namespace Pythagorean.Faces

open Set Filter

variable {d : ℕ} {X K I R : Type} [Field K] {η : D →* Kˣ} {P : Ultrafilter X}
  {S T : Set (X → K)} {π : X → Sample (Variables d)}

def CanFreeze (P : Ultrafilter X) (π : X → Sample (Variables d)) (S T : Set (X → K)) :=
  ∀ A ∈ P, ∃ (C : ℕ) (ρ : Sample (Variables d) → X),
    (¬ Thin C {u | ρ u ∈ A ∧ π (ρ u) = u}) ∧
    (∀ f ∈ S, f ∘ ρ ∈ Sides d K) ∧ (∀ f ∈ T, Omits none (f ∘ ρ))

omit [Field K] in
theorem CanFreeze.mono {S' T' : Set (X → K)} (h : CanFreeze P π S T)
    (hs : S' ⊆ S) (ht : T' ⊆ T) : CanFreeze P π S' T' := by
  intro A hA
  obtain ⟨C,ρ,he,hg,hf⟩ := h A hA
  exact ⟨C,ρ,he,fun f h => hg f (hs h),fun f h => hf f (ht h)⟩

theorem Least.freeze_bound {w : Presentation (Variables d) K η} (hw : Least w)
    (h : CanFreeze P π S T) (ht : T.Finite)
    (ha : sampleMap P (sumValue η ∘ π) ∈ acl (Generated P S) (sampleMap P '' T)) :
    w.topList.ncard ≤ T.ncard := by
  obtain ⟨A,hA,U,hu,hs,he⟩ := determination_of_acl ha
  obtain ⟨C,ρ,hρ,hg,hf⟩ := h A hA
  let F := fun f : X → K => f ∘ ρ
  refine le_trans ?_ (ncard_image_le (f := F) ht)
  refine hw.bound hρ (ht.image _) ?_ (hu.image F) ?_ ?_
  · rintro _ ⟨f,h',rfl⟩
    exact hf f h'
  · rintro _ ⟨f,h',rfl⟩
    exact (hs h').elim (fun hh => Or.inr (hg f hh)) (fun hh => Or.inl ⟨f,hh,rfl⟩)
  intro Y Q σ hσ H hH
  have hh : sampleMap Q (sumValue η ∘ σ) =
      sampleMap Q ((sumValue η ∘ π) ∘ (ρ ∘ σ)) := by
    apply Germ.coe_eq.mpr
    exact hσ.mono fun _ hy => congrArg (sumValue η) hy.2.symm
  rw [hh]
  exact he Q (ρ ∘ σ) (hσ.mono fun _ hy => hy.1) H fun g h' => hH _ ⟨g,h',rfl⟩

omit [Field K] in
theorem freeze_from_coordinates [Fintype I] [Fintype R] {C D L : ℕ}
    {Q : Ultrafilter (Sample I)} (hq : (Q : Filter (Sample I)) ≤ typical I C)
    (σ : Tuple I → Tuple (Variables d))
    (ρ : Tuple R → Tuple (Variables d) → Tuple I)
    (h : ∀ N x, x ∈ cube I C N →
      (σ x ∈ cube (Variables d) L N) ∧ ∃ r ∈ cube R D N, ρ r (σ x) = x)
    (hd : Fintype.card I = Fintype.card R + Fintype.card (Variables d))
    {U V : Set (Sample I → K)}
    (hu : ∀ r f, f ∈ U → f ∘ unpack ρ r ∈ Sides d K)
    (hv : ∀ r f, f ∈ V → Omits none (f ∘ unpack ρ r)) :
    CanFreeze Q (fun u => (u.1,σ u.2)) U V := by
  intro A hA
  let E := fun t => {u : Sample (Variables d) |
    (u.1,ρ t u.2) ∈ A ∧ (u.1,σ (ρ t u.2)) = u}
  have he : ∀ N x, x ∈ cube I C N → (N,x) ∈ A →
      ∃ r ∈ cube R D N, ∃ y ∈ cube (Variables d) L N, ρ r y = x ∧ (N,y) ∈ E r := by
    intro N x hx ha
    obtain ⟨hy,r,hr,hx'⟩ := h N x hx
    exact ⟨r,hr,σ x,hy,hx',by simp [E,hx',ha]⟩
  obtain ⟨r,hr⟩ := freeze_to (not_thin_of_mem hq hA) E ρ he hd
  exact ⟨L,unpack ρ r,hr,hu r,hv r⟩

end Pythagorean.Faces

