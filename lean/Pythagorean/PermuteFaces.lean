import Pythagorean.FacePresentation

/-!
# Reindexing a presentation by any finite set of the same cardinality
-/

noncomputable section

namespace Pythagorean.Faces

open Filter Finset Set
open scoped Classical

variable {I J K : Type} [Fintype I] [Fintype J] [Field K] {η : D →* Kˣ}

def relabelAt (e : I ≃ J) (u : Sample J) : Sample I := (u.1,u.2 ∘ e)

theorem relabel_sum (e : I ≃ J) : sumValue η ∘ relabelAt e = sumValue η := by
  funext u
  exact congrArg (atInteger η) (Equiv.sum_comp e u.2)

theorem relabel_dense (e : I ≃ J) {C : ℕ} {A : Set (Sample I)} (h : ¬ Thin C A) :
    ¬ Thin C (relabelAt e ⁻¹' A) := by
  intro hn
  apply h
  unfold Thin at hn ⊢
  refine hn.congr' (Eventually.of_forall fun N => ?_)
  simp only [total,Fintype.card_congr e]
  refine congrArg (· / ((N:ℝ)+1)^Fintype.card J) ?_
  refine Finset.sum_bij' (fun x _ => x ∘ e) (fun y _ => y ∘ e.symm) ?_ ?_ ?_ ?_ ?_
  · exact fun x hx => mem_cube.mpr fun i => mem_cube.mp hx (e i)
  · exact fun y hy => mem_cube.mpr fun j => mem_cube.mp hy (e.symm j)
  · intro x _
    funext i
    simp
  · intro y _
    funext j
    simp
  · exact fun _ _ => rfl

def Presentation.relabel (w : Presentation I K η) (e : I ≃ J) : Presentation J K η where
  C := w.C
  E := relabelAt e ⁻¹' w.E
  large := relabel_dense e w.large
  S := (fun f => f ∘ relabelAt e) '' w.S
  finite := w.finite.image _
  faces := by
    rintro _ ⟨f,hf,rfl⟩
    obtain ⟨j,hj⟩ := w.faces f hf
    refine ⟨e j,fun n x y h => hj n (x ∘ e) (y ∘ e) ?_⟩
    exact fun i hi => h (e i) (fun he => hi (e.injective he))
  law := by
    intro Y Q π hp H hH
    rw [← relabel_sum (η := η) e]
    exact w.law Q (relabelAt e ∘ π) hp H fun t ht => hH _ ⟨t,ht,rfl⟩

end Pythagorean.Faces

