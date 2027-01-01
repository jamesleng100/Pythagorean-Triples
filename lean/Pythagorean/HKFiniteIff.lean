import Pythagorean.HKExtract

/-!
# A finite testing inverse statement is equivalent to the prime-cycle inverse
-/

noncomputable section

namespace Pythagorean.Cube.Scale

open Filter Finset Sieve Concentration
open scoped Topology ComplexConjugate

variable {S : Scale}

variable {d : ℕ} {f : S.Arr}

theorem detect_from_path {r : ℕ} {a : ℕ → ℕ}
    (h : ∀ m, ∀ᶠ i in S.U, Meets d (f i) (initial_tests r a m)) :
    ∃ p : S.Ph, Character d p ∧ ¬ Silent (f * val p) := by
  let P (k i : ℕ) (p : S.G i → Circle) :=
    testLevel r ≤ ‖cmean (fun x => f i x * (p x:ℂ))‖ ∧ derivative_test d k (a k) p
  have he (m : ℕ) : ∀ᶠ i in S.U, ∃ p, ∀ k < m, P k i p := by
    filter_upwards [h m] with i hi
    obtain ⟨p,hp,hu⟩ := (meets_path _ _ _ _ _).mp hi
    exact ⟨p,fun k hk => ⟨hp,hu k hk⟩⟩
  obtain ⟨p,hp⟩ := simultaneous P he
  refine ⟨p,character_of_tests (a := a) (fun k => (hp k).mono fun _ hi => hi.2),?_⟩
  intro hs
  unfold Silent at hs
  obtain ⟨i,hi,ht⟩ := ((hp 0).and ((tendsto_zero_iff_norm_tendsto_zero.mp hs).eventually
    (gt_mem_nhds (testLevel_pos r)))).exists
  exact ht.not_ge hi.1

theorem FiniteInverse.inverse (h : FiniteInverse) : Inverse := by
  intro S d hd f hf _ hn
  obtain ⟨ε,he,hh⟩ := persistent (fun i => moment_nn _ _) hn
  by_contra ha
  let B := {t : TestList | ∀ᶠ i in S.U, ¬ Meets d (f i) t}
  have hb : Bar B := by
    intro r a
    by_contra hx
    apply ha
    apply detect_from_path (r := r) (a := a)
    intro m
    by_contra hm
    exact hx ⟨m,Ultrafilter.eventually_not.mpr hm⟩
  obtain ⟨m,L,ht⟩ := h d hd ε he B hb
  have hl (t : L) : ∀ᶠ i in S.U, t.val ∈ B → ¬Meets d (f i) t.val := by
    by_cases h' : t.val ∈ B
    · exact (show ∀ᶠ i in S.U, ¬Meets d (f i) t.val from h').mono (fun _ hi _ => hi)
    exact Eventually.of_forall fun _ h'' => (h' h'').elim
  obtain ⟨i,hi,hm,hu⟩ := (hh.and ((S.grows.eventually (eventually_ge_atTop m)).and
    (eventually_all.mpr hl))).exists
  obtain ⟨t,ht',hb',hz⟩ := ht (S.M i) hm (f i) (hf i) hi
  exact hu ⟨t,ht'⟩ hb' hz

theorem finite_iff : FiniteInverse ↔ Inverse := ⟨FiniteInverse.inverse,Inverse.finite⟩

end Pythagorean.Cube.Scale
