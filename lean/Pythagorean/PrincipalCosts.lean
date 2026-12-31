import Pythagorean.PrincipalCover

/-!
# Comparing the covering events under the two laws
-/

noncomputable section

namespace Pythagorean.Principal.Tree

open Set
open scoped Classical

variable {I G B : Type} [Fintype I] [CommGroup G] [Fintype B] (T : Tree I G)
    {μ ν : Mass (I → G)} {η ε κ : ℝ}

def endpointCost (I B : Type) [Fintype I] [Fintype B] (η : ℝ) :=
  (((stageCost I η+1)*(stageCost I η+1)+1)+1)^Fintype.card B+1

theorem endpoint_bound (hn : Independent ν) (he : 0 < η) (hk : 0 ≤ κ) (h : Near μ ν κ)
    (a b : B → ℕ) (i : I) :
    μ {x | T.endpoint ν η a b i x} ≤ η + endpointCost I B η * κ := by
  have hc : Control (endpointCost I B η) {x | T.endpoint ν η a b i x} := by
    have hp : 0 ≤ stageCost I η := by unfold stageCost heavyCost boxesCost; positivity
    exact Control.some (P := fun r x => T.jumpAt i (a r - 1) ν η x ∨ T.singleAt i (b r) ν η x)
      (by positivity : 0 ≤ (stageCost I η+1)*(stageCost I η+1)+1)
      (fun r => (T.jump_control i _ hn.total he).union (T.single_control i _ hn.total he) hp)
  have hs : {x | T.endpoint ν η a b i x} ⊆ T.loss i ν η := by
    rintro x ⟨r,hr|hr⟩
    · exact ⟨_,hr.1.1,hr.2⟩
    exact ⟨_,hr.1.1,hr.2⟩
  have ht := (ν.mono hs).trans (T.loss_bound i hn he)
  linarith only [ht,(abs_le.mp (hc.event hk h)).2]

omit [Fintype I] [Fintype B] in
theorem double_bound (hn : Independent ν) (he : 0 < η) (hk : 0 ≤ κ) (h : Near μ ν κ)
    (hp : 0 ≤ ε) {a b : B → ℕ} (hr : ∀ r i, ν (T.crossing ν η i (a r) (b r)) ≤ ε)
    (r : B) (i j : I) :
    μ {x | T.twoCross ν η a b r i j x} ≤ ε^2 + (crossCost η)^2 * κ := by
  by_cases hij : i = j
  · have hz : {x | T.twoCross ν η a b r i j x} = ∅ := eq_empty_of_forall_notMem
      (fun _ hx => hx.1 hij)
    rw [hz,μ.empty]
    positivity
  have heq : {x | T.twoCross ν η a b r i j x} =
      T.crossing ν η i (a r) (b r) ∩ T.crossing ν η j (a r) (b r) := by
    ext x
    exact ⟨fun hx => hx.2,fun hx => ⟨hij,hx⟩⟩
  rw [heq,sq (crossCost η)]
  have hc := (T.crossing_control hn.total he i (a r) (b r)).inter
    (T.crossing_control hn.total he j (a r) (b r)) (by unfold crossCost heavyCost; positivity)
  have ht := T.pair_bound hn hij hp (hr r i) (hr r j)
  linarith only [ht,(abs_le.mp (hc.event hk h)).2]

end Pythagorean.Principal.Tree

