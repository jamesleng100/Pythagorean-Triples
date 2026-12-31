import Pythagorean.TorusShift
import Pythagorean.CloseTest

/-!
# Many local translates meet the same positive event
-/

noncomputable section

namespace Pythagorean.Local

open Set CompactCharacters Bohr Filter Successive Sieve
open scoped Topology

variable {I : Type} [Fintype I] {P : Ultrafilter Five} {ε δ : ℝ}
  {k n : ℕ} {E : Set Param}

theorem many_translations (hp : (P : Filter Five) ≤ five) (ha : Cancellation)
    (he : Rich weights P E ε) (hε : 0 < ε)
    (hn : (k:ℝ) < n * (ε/2)) (η : D →* (I → Torus))
    (f : C(UnitAddTorus I,ℝ)) (h₀ : ∀ x, 0 ≤ f x) (h₁ : ∀ p ∈ E, f (coords η (legTwo p)) = 1) :
    ∃ A ∈ near, ∀ q : Fin n → D, (∀ i, q i ∈ A) →
      ∃ p, (k:ℝ) < ∑ i, f (coords η (q i * legTwo p)) := by
  classical
  let a := fun p => f (coords η (legTwo p))
  let b := fun q p => f (coords η (q * legTwo p))
  let A := {q : D | ∀ᶠ i in (P : Filter Five),
    (weights i).mean (fun p => a p - b q p) < ε/2}
  have hA : A ∈ near := eventually_curry_iff.mp
    ((small_translation η hp ha f).eventually (gt_mem_nhds (half_pos hε)))
  refine ⟨A,hA,?_⟩
  intro q hq
  have hh : ∀ᶠ i in (P : Filter Five), ∀ j, (weights i).mean
      (fun p => a p - b (q j) p) < ε/2 :=
    eventually_all.mpr hq
  have hl (p) : E.indicator (fun _ => (1:ℝ)) p ≤ a p := by
    by_cases h : p ∈ E
    · rw [indicator_of_mem h]; exact (h₁ p h).ge
    rw [indicator_of_notMem h]; exact h₀ _
  by_contra! hu
  apply he
  filter_upwards [hh] with i hi
  have hf : (weights i).mean (fun p => ∑ j, b (q j) p) ≤ (k:ℝ) :=
    ((weights i).mean_mono hu).trans_eq ((weights i).mean_const _)
  rw [Weights.mean_sum] at hf
  have hv := Finset.sum_le_sum (s := Finset.univ) (fun j _ => (hi j).le)
  simp only [Weights.mean_sub,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul] at hv
  have hr : n * (weights i).mean a < n * ε := by linarith
  exact ((weights i).mean_mono hl).trans_lt (lt_of_mul_lt_mul_left hr (Nat.cast_nonneg _))

theorem approximate_shifts (hp : (P : Filter Five) ≤ five) (ha : Cancellation)
    (he : Rich weights P E ε) (hε : 0 < ε)
    (hn : (k:ℝ) < n * (ε/2)) (η : D →* (I → Torus)) (hδ : 0 < δ) :
    ∃ A ∈ near, ∀ q : Fin n → D, (∀ i, q i ∈ A) →
      ∃ (j : Fin k ↪ Fin n) (p : Param) (a : Fin k → Param), ∀ l, a l ∈ E ∧
        dist (coords η (q (j l) * legTwo p)) (coords η (legTwo (a l))) < δ := by
  classical
  obtain ⟨f,hf,h₁,h₀⟩ := close_test ((coords η ∘ legTwo) '' E) hδ
  obtain ⟨A,hA,h⟩ := many_translations hp ha he hε hn η f (fun x => (hf x).1)
    (fun p hh => h₁ _ ⟨p,hh,rfl⟩)
  refine ⟨A,hA,fun q hq => ?_⟩
  obtain ⟨p,hp⟩ := h q hq
  obtain ⟨j,hj⟩ := many_indices _ (fun _ => (hf _).2) hp
  have hh (l : Fin k) : ∃ b ∈ E,
      dist (coords η (q (j l) * legTwo p)) (coords η (legTwo b)) < δ := by
    obtain ⟨_,⟨b,hb,rfl⟩,h⟩ := h₀ _ (hj l)
    exact ⟨b,hb,h⟩
  choose a ha hd using hh
  exact ⟨j,p,a,fun l => ⟨ha l,hd l⟩⟩

end Pythagorean.Local

