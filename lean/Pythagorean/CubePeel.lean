import Pythagorean.CubeWindow

/-!
# Successive removal of arbitrary multiplicative factors

The other inputs may be arbitrary bounded functions. For each removed
factor we retain an interval intersected with one congruence class.
-/

noncomputable section

namespace Pythagorean.Cube

open Gaussian Filter Finset
open scoped Classical

def Narrow (a : Lattice) (N H : ℕ) (u : ℤ → Prop) :=
  ∃ (Q b : ℕ) (r : Cells Q b), Q ∣ H ∧ u = strip a N r

def applyMasks (s : Finset Eight) (u : Eight → ℤ → Prop) (f : Eight → ℤ → ℂ)
    (j : Eight) := if j ∈ s then indicator (u j) else f j

variable {L : Eight → Lattice} {δ : ℝ}

theorem Structure.peel (h : Structure) (hL : Separate L) (ha : Oblique L)
    (hd : 0 < δ) (i : Eight) :
    ∃ (Q b : ℕ) (α : ℝ), 0 < Q ∧ 0 < α ∧
      ∀ᶠ N : ℕ in atTop, ∀ (f : Eight → ℤ → ℂ) (w : Bool → ℤ → ℂ),
        (∀ j t, ‖f j t‖ ≤ 1) → (∀ j t, ‖w j t‖ ≤ 1) →
        (∃ χ, f i = clip (2*N) χ) → δ * scale N ≤ ‖window L N f w‖ →
        ∃ r : Cells Q b, α * scale N ≤
          ‖window L N (Function.update f i (indicator (strip (L i) N r))) w‖ := by
  obtain ⟨Q,b,α,hQ,_,hα,ht⟩ := h.strip_detect (ha i) (other i)
    (Sum.elim L axes) (transverse_window ha hL i) hd
  refine ⟨Q,b,α,hQ,hα,?_⟩
  filter_upwards [ht] with N hn
  rintro f w hf hw ⟨χ,hχ⟩ hh
  rw [window_corr L N f w hχ] at hh
  have hb (j : Eight ⊕ Bool) (_ : j ∈ other i) (t : ℤ) : ‖Sum.elim f w j t‖ ≤ 1 := by
    cases j with
    | inl j => exact hf _ _
    | inr j => exact hw _ _
  obtain ⟨r,hr⟩ := hn χ _ hb hh
  exact ⟨r,by rw [window_restrict]; exact hr⟩

theorem Structure.remove_phases (h : Structure) (hL : Separate L) (ha : Oblique L)
    (hd : 0 < δ) (s : Finset Eight) :
    ∃ (d H : ℕ) (α : ℝ), 0 < H ∧ 0 < α ∧
      ∀ᶠ N : ℕ in atTop, ∃ u : Fin d → Eight → ℤ → Prop,
        (∀ r, ∀ i ∈ s, Narrow (L i) N H (u r i)) ∧
        ∀ (f : Eight → ℤ → ℂ) (w : Bool → ℤ → ℂ),
        (∀ j t, ‖f j t‖ ≤ 1) → (∀ j t, ‖w j t‖ ≤ 1) →
        (∀ i ∈ s, ∃ χ, f i = clip (2*N) χ) → δ * scale N ≤ ‖window L N f w‖ →
        ∃ r, α * scale N ≤ ‖window L N (applyMasks s (u r) f) w‖ := by
  induction s using Finset.induction_on generalizing δ with
  | empty =>
    refine ⟨1,1,δ,one_pos,hd,Eventually.of_forall fun N =>
      ⟨fun _ _ _ => True,by simp,fun f w _ _ _ hh => ⟨0,?_⟩⟩⟩
    have he : applyMasks ∅ (fun _ _ => True) f = f := by funext j; simp [applyMasks]
    rw [he]
    exact hh
  | @insert i s hi ih =>
    obtain ⟨Q,b,β,hQ,hβ,h₁⟩ := h.peel hL ha hd i
    obtain ⟨d,H,α,hH,hα,h₂⟩ := ih hβ
    let e := Fintype.equivFin (Cells Q b × Fin d)
    refine ⟨Fintype.card (Cells Q b × Fin d),Q*H,α,by positivity,hα,?_⟩
    filter_upwards [h₁,h₂] with N hp hu
    obtain ⟨u,hs,ht⟩ := hu
    let U := fun r : Cells Q b × Fin d => Function.update (u r.2) i (strip (L i) N r.1)
    refine ⟨fun r => U (e.symm r),fun r j hj => ?_,?_⟩
    · rcases mem_insert.mp hj with rfl|hj'
      · exact ⟨Q,b,(e.symm r).1,dvd_mul_right _ _,Function.update_self _ _ _⟩
      have hji : j ≠ i := fun he => hi (he ▸ hj')
      obtain ⟨q,k,t,hq,he⟩ := hs (e.symm r).2 j hj'
      exact ⟨q,k,t,hq.trans (dvd_mul_left _ _),(Function.update_of_ne hji _ _).trans he⟩
    intro f w hf hw hχ hh
    obtain ⟨r,hr⟩ := hp f w hf hw (hχ i (mem_insert_self _ _)) hh
    let g := Function.update f i (indicator (strip (L i) N r))
    have hg (j : Eight) (t : ℤ) : ‖g j t‖ ≤ 1 := by
      by_cases hj : j = i
      · rw [hj,show g i = _ from Function.update_self _ _ _]
        exact indicator_bound _ _
      rw [show g j = f j from Function.update_of_ne hj _ _]
      exact hf _ _
    have hψ (j : Eight) (hj : j ∈ s) : ∃ χ, g j = clip (2*N) χ := by
      have hji : j ≠ i := fun he => hi (he ▸ hj)
      rw [show g j = f j from Function.update_of_ne hji _ _]
      exact hχ _ (mem_insert_of_mem hj)
    obtain ⟨t,ht'⟩ := ht g w hg hw hψ hr
    refine ⟨e (r,t),?_⟩
    simp only [e.symm_apply_apply]
    have he : applyMasks (insert i s) (U (r,t)) f = applyMasks s (u t) g := by
      funext j
      by_cases hj : j = i
      · simp [hj,applyMasks,U,g,hi]
      simp [applyMasks,U,g,hj]
    rw [he]
    exact ht'

end Pythagorean.Cube

