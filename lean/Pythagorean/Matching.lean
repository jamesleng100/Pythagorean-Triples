import Pythagorean.Bernoulli

/-!
# Probability of missing every recovery pair
-/

noncomputable section

namespace Pythagorean.Recovery

open Finset

variable {I J : Type} {a b : J → I}

/-- The endpoints of these pairs are all distinct. -/
structure Matching (a b : J → I) : Prop where
  left : Function.Injective a
  right : Function.Injective b
  separate : ∀ i j, a i ≠ b j

def missed (a b : J → I) (s : Finset J) (ω : Sample I) : ℝ :=
  ∏ j ∈ s, (1 - bit ω (a j) * bit ω (b j))

theorem missed_nonneg (s : Finset J) (ω : Sample I) : 0 ≤ missed a b s ω := by
  apply prod_nonneg
  intro j _
  unfold bit
  split <;> split <;> norm_num

theorem missed_all (s : Finset J) (ω : Sample I)
    (h : ∀ j ∈ s, ¬ (ω (a j) = true ∧ ω (b j) = true)) : missed a b s ω = 1 := by
  apply prod_eq_one
  intro j hj
  specialize h j hj
  by_cases h₁ : ω (a j) = true
  · have hb : ω (b j) ≠ true := fun hb => h ⟨h₁,hb⟩
    simp [bit,h₁,hb]
  · simp [bit,h₁]

variable [DecidableEq I]

theorem missed_flip (s : Finset J) (ω : Sample I) {i : I}
    (ha : ∀ j ∈ s, a j ≠ i) (hb : ∀ j ∈ s, b j ≠ i) :
    missed a b s (flip i ω) = missed a b s ω := by
  apply prod_congr rfl
  intro j hj
  rw [bit_flip_ne (ha j hj),bit_flip_ne (hb j hj)]

variable [Fintype I]

theorem mean_missed (h : Matching a b) (s : Finset J) (t : ℝ) :
    mean t (missed a b s) = (1 - t^2)^s.card * mean t (fun _ : Sample I => 1) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [show missed a b ∅ = (fun _ => 1) from funext fun _ => Finset.prod_empty]
    simp
  | @insert j s hj ih =>
    have ha : ∀ i ∈ s, i ≠ j := fun i hi he => hj (he ▸ hi)
    let f := missed a b s
    have hf₁ (ω : Sample I) : f (flip (a j) ω) = f ω :=
      missed_flip s ω (fun i hi e => ha i hi (h.left e)) (fun i _ => (h.separate j i).symm)
    have hf₂ (ω : Sample I) : f (flip (b j) ω) = f ω :=
      missed_flip s ω (fun i _ => h.separate i j) (fun i hi e => ha i hi (h.right e))
    have he : mean t (fun ω => bit ω (a j) * (bit ω (b j) * f ω)) =
        t * (t * mean t f) := by
      rw [mean_bit (a j) t (fun ω => bit ω (b j) * f ω)
        (by intro ω; rw [bit_flip_ne (h.separate j j).symm,hf₁]),
        mean_bit (b j) t f hf₂]
    have hstep : mean t (missed a b (insert j s)) =
        mean t f - mean t (fun ω => bit ω (a j) * (bit ω (b j) * f ω)) := by
      unfold mean
      rw [← sum_sub_distrib]
      apply sum_congr rfl
      intro ω _
      unfold f missed
      rw [prod_insert hj]
      ring
    rw [hstep,he,card_insert_of_notMem hj,pow_succ]
    unfold f
    rw [ih]
    ring

end Pythagorean.Recovery
