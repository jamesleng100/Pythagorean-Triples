import Pythagorean.LeastFace

/-!
# Lower bound for any new list on the distinguished face

All other faces can have arbitrary finite length.
-/

noncomputable section

namespace Pythagorean.Faces

open Set Filter

variable {d : ℕ} {K X : Type} [Field K] {η : D →* Kˣ}
  {w : Presentation (Variables d) K η}

def Sides (d : ℕ) (K : Type) := {f : Sample (Variables d) → K | ∃ i, Omits (some i) f}

theorem Least.bound (hw : Least w) {C : ℕ} {E : Set (Sample (Variables d))}
    {F S : Set (Sample (Variables d) → K)}
    (he : ¬ Thin C E) (hf : F.Finite) (ho : ∀ f ∈ F, Omits none f)
    (hs : S.Finite) (hu : S ⊆ F ∪ Sides d K)
    (h : Determination E S (sumValue η)) : w.topList.ncard ≤ F.ncard := by
  have hh : ∀ f ∈ S, ∃ i, Omits i f := by
    intro f h'
    rcases hu h' with h'|⟨j,hj⟩
    · exact ⟨none,ho f h'⟩
    exact ⟨some j,hj⟩
  let v : Presentation (Variables d) K η := ⟨C,E,he,S,hs,hh,h⟩
  have ht : v.topList ⊆ F := fun _ h => (hu h.1).resolve_right h.2
  exact (hw.width v).trans (ncard_le_ncard ht hf)

theorem not_thin_of_mem {I : Type} [Fintype I] {C : ℕ} {E : Set (Sample I)}
    {P : Ultrafilter (Sample I)} (hp : (P : Filter (Sample I)) ≤ typical I C)
    (h : E ∈ P) : ¬ Thin C E := by
  intro hn
  have hm : Eᶜ ∈ typical I C := by
    change Thin C Eᶜᶜ
    rwa [compl_compl]
  exact (Ultrafilter.compl_mem_iff_notMem.mp (hp hm)) h

theorem Least.bound_at_sample (hw : Least w) {C : ℕ}
    {P : Ultrafilter (Sample (Variables d))} {F : Set (Sample (Variables d) → K)}
    (hp : (P : Filter (Sample (Variables d))) ≤ typical (Variables d) C)
    (hf : F.Finite) (ho : ∀ f ∈ F, Omits none f)
    (h : IsAlgebraic (Generated P (F ∪ Sides d K)) (read P (sumValue η))) :
    w.topList.ncard ≤ F.ncard := by
  obtain ⟨E,hE,S,hs,hu,ht⟩ := finite_determination (f := sumValue η) h
  exact hw.bound (not_thin_of_mem hp hE) hf ho hs hu ht

end Pythagorean.Faces

