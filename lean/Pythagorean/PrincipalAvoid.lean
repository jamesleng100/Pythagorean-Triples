import Pythagorean.PrincipalMass

/-!
# Avoiding collisions of the identity permutation by choosing one row at a time

Once a permutation moves the new row, equality of its sum with the
diagonal sum prescribes one difference. Permutations fixing that row
are handled by the induction hypothesis.
-/

noncomputable section

namespace Pythagorean.Principal

open Equiv Finset Function
open scoped Classical

variable {I X G : Type} [Fintype I] [AddCommGroup G]
    {μ : Mass X} {A : Set X} {ε : ℝ} {t : X → I → G}

def Dispersed (μ : Mass X) (A : Set X) (t : X → I → G) (ε : ℝ) :=
  ∀ i j, i ≠ j → ∀ r, μ {x | x ∈ A ∧ t x j - t x i = r} ≤ ε

theorem avoid_fibres (he : 0 ≤ ε) (hd : Dispersed μ A t ε)
    (ha : Fintype.card (Perm I) * ε < μ A) (i : I) (r : Perm I → G) :
    ∃ x ∈ A, ∀ σ : Perm I, σ i ≠ i → t x (σ i) - t x i ≠ r σ := by
  let E := fun σ : Perm I => {x | x ∈ A ∧ σ i ≠ i ∧ t x (σ i) - t x i = r σ}
  have h (σ : Perm I) : μ (E σ) ≤ ε := by
    by_cases hh : σ i = i
    · simpa [E,hh,μ.empty] using he
    refine le_trans (μ.mono ?_) (hd i _ (Ne.symm hh) (r σ))
    exact fun x hx => ⟨hx.1,hx.2.2⟩
  by_contra! hn
  have hs : A ⊆ ⋃ σ ∈ univ, E σ := by
    intro x hx
    obtain ⟨σ,hσ,ht⟩ := hn x hx
    exact Set.mem_iUnion₂.mpr ⟨σ,mem_univ _,hx,hσ,ht⟩
  apply ha.not_ge
  refine ((μ.mono hs).trans (μ.cover univ E)).trans ((sum_le_sum fun σ _ => h σ).trans_eq ?_)
  rw [sum_const,card_univ,nsmul_eq_mul]

def discrepancy (t : X → I → G) (u : I → X) (σ : Perm I) :=
  ∑ j, (t (u j) (σ j) - t (u j) j)

theorem isolate_zero (he : 0 ≤ ε) (hd : Dispersed μ A t ε)
    (ha : Fintype.card (Perm I) * ε < μ A) (s : Finset I) :
    ∃ u : I → X, (∀ j, u j ∈ A) ∧ ∀ σ : Perm I, (∀ j ∉ s, σ j = j) →
      discrepancy t u σ = 0 → 1 = σ := by
  induction s using Finset.induction_on with
  | empty =>
    have hx : A.Nonempty := by
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty.mp h,μ.empty] at ha
      exact ha.not_ge (by positivity)
    obtain ⟨x,hx'⟩ := hx
    exact ⟨fun _ => x,fun _ => hx',fun σ h _ => Equiv.ext fun j => (h j (notMem_empty _)).symm⟩
  | @insert i s hi ih =>
    obtain ⟨u,hu,hs⟩ := ih
    let r := fun σ : Perm I =>
      ∑ j ∈ univ.erase i, (t (u j) (σ j) - t (u j) j)
    obtain ⟨x,hx,h⟩ := avoid_fibres he hd ha i (fun σ => -r σ)
    refine ⟨update u i x,fun j => ?_,?_⟩
    · by_cases hj : j = i
      · simpa only [hj,update_self] using hx
      rw [update_of_ne hj]
      exact hu j
    intro σ hσ h₀
    have hr (y : X) : discrepancy t (update u i y) σ =
        r σ + (t y (σ i) - t y i) := by
      unfold discrepancy
      rw [← sum_erase_add _ _ (mem_univ i),update_self]
      exact congrArg (· + (t y (σ i) - t y i)) (sum_congr rfl fun j hj => by
        rw [update_of_ne (mem_erase.mp hj).1])
    rw [hr] at h₀
    have hi' : σ i = i := by
      by_contra hn
      exact h σ hn (eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans h₀))
    apply hs σ
    · intro j hj
      by_cases hij : j = i
      · rwa [hij]
      exact hσ j (by simp [hij,hj])
    have h₁ := hr (u i)
    rw [update_eq_self,hi',sub_self] at h₁
    rw [hi',sub_self] at h₀
    exact h₁.trans h₀

end Pythagorean.Principal

