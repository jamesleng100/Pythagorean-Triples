import Pythagorean.PrincipalCosts

/-!
# Counting bad pairs and the bounded list of endpoint tests
-/

noncomputable section

namespace Pythagorean.Principal.Tree

open Set
open scoped Classical

variable {I G : Type} [Fintype I] [CommGroup G] (T : Tree I G)
    {μ ν : Mass (I → G)} {η κ : ℝ} {m : ℕ}

def errorFactor (I : Type) [Fintype I] (m : ℕ) (η : ℝ) :=
  let d := (Fintype.card I : ℝ)
  d * endpointCost I (Fin (Fintype.card I*m+1)) η + (d*m+1) * d^2 * (crossCost η)^2

theorem endpointCost_nonneg (I B : Type) [Fintype I] [Fintype B] (η : ℝ) :
    0 ≤ endpointCost I B η := by
  unfold endpointCost stageCost boxesCost heavyCost
  positivity

theorem error_nonneg (I : Type) [Fintype I] (m : ℕ) (η : ℝ) : 0 ≤ errorFactor I m η := by
  have := endpointCost_nonneg I (Fin (Fintype.card I*m+1)) η
  dsimp only [errorFactor]
  positivity

theorem aggregate (hn : Independent ν) (he : 0 < η) (hu : η ≤ 1)
    (hk : 0 ≤ κ) (h : Near μ ν κ) (hm : 0 < m) (l : ℕ) :
    let d := (Fintype.card I : ℝ)
    μ (T.lightSuccess ν η l) ≤ d*η + (d*m+1)*d^2*(1/(m:ℝ))^2 + errorFactor I m η * κ := by
  obtain ⟨a,b,hab,hcov⟩ := T.rounds hn.total η hm l
  have hs := T.cover_light hn.total hu (fun r => (hab r).2.1) hcov
  have h₁ := μ.finite_bound (P := fun i => T.endpoint ν η a b i)
    (T.endpoint_bound hn he hk h a b)
  have h₂ := T.double_bound hn he hk h (by positivity : 0 ≤ 1/(m:ℝ))
    (a := a) (b := b) (fun r => (hab r).2.2)
  have h₃ := μ.finite_bound (P := fun r x => ∃ i j, T.twoCross ν η a b r i j x)
    (fun r => μ.finite_bound (P := fun i x => ∃ j, T.twoCross ν η a b r i j x)
      (fun i => μ.finite_bound (P := fun j => T.twoCross ν η a b r i j) (h₂ r i)))
  refine ((μ.mono hs).trans ((μ.union_le _ _).trans (add_le_add h₁ h₃))).trans_eq ?_
  simp only [errorFactor,Fintype.card_fin,Nat.cast_add,Nat.cast_mul,Nat.cast_one]
  ring

end Pythagorean.Principal.Tree

