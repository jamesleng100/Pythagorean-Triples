import Pythagorean.PermuteFaces

/-!
# Lexicographic minimization of a counterexample
-/

noncomputable section

namespace Pythagorean.Faces

open Set PrimeScale

abbrev Variables (d : ℕ) := Option (Fin d)

variable {K : Type} [Field K] {η : D →* Kˣ} {d : ℕ}

def Presentation.topList (w : Presentation (Variables d) K η) :=
  {f ∈ w.S | ¬ ∃ i, Omits (some i) f}

theorem Presentation.top_finite (w : Presentation (Variables d) K η) : w.topList.Finite :=
  w.finite.subset fun _ h => h.1

theorem Presentation.top_omits (w : Presentation (Variables d) K η)
    {f : Sample (Variables d) → K} (hf : f ∈ w.topList) : Omits none f := by
  obtain ⟨i,hi⟩ := w.faces f hf.1
  cases i with
  | none => exact hi
  | some j => exact (hf.2 ⟨j,hi⟩).elim

structure Least (w : Presentation (Variables d) K η) : Prop where
  dimension : ∀ n < d, ¬ Nonempty (Presentation (Variables n) K η)
  width : ∀ w' : Presentation (Variables d) K η, w.topList.ncard ≤ w'.topList.ncard

theorem choose_least (hd : Diffuse η) (h : Nonempty (Presentation Axes K η)) :
    ∃ d : ℕ, 0 < d ∧ ∃ w : Presentation (Variables d) K η, Least w := by
  classical
  let P := fun d => Nonempty (Presentation (Variables d) K η)
  have hp : ∃ d, P d := ⟨6,⟨h.some.relabel (Fintype.equivOfCardEq (by decide))⟩⟩
  let d := Nat.find hp
  have hh : P d := Nat.find_spec hp
  have he : 0 < d := by
    by_contra! hn
    have h₀ : P 0 := (show d = 0 by omega) ▸ hh
    exact h₀.some.impossible_one hd
  let Q := fun n => ∃ w : Presentation (Variables d) K η, w.topList.ncard = n
  have hq : ∃ n, Q n := ⟨_,hh.some,rfl⟩
  obtain ⟨w,hw⟩ := Nat.find_spec hq
  exact ⟨d,he,w,fun n hn => Nat.find_min hp hn,fun u =>
    hw.le.trans (Nat.find_min' hq ⟨u,rfl⟩)⟩

theorem field_of_no_least {p : ℕ} [Fact p.Prime]
    (h : ∀ (K : Type) [Field K] [Algebra (ZMod p) K] [IsAlgClosed K] (η : D →* Kˣ),
      Diffuse η → ∀ d : ℕ, 0 < d → ∀ w : Presentation (Variables d) K η, ¬ Least w) :
    FieldInput p := by
  intro K _ _ _ η hd C P hp he
  have ha : IsAlgebraic (fieldOfFaces P K) (read P (sumValue η)) := by
    let a : fieldOfFaces P K := ⟨_,he⟩
    exact isAlgebraic_algebraMap (A := Fiber P K) a
  obtain ⟨d,h₁,w,hw⟩ := choose_least hd (has_presentation hp ha)
  exact h K η hd d h₁ w hw

end Pythagorean.Faces

