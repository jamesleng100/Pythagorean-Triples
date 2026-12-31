import Pythagorean.SecondQuotient

/-!
# Collisions of finitely many observations

The number of equal ordered pairs is at least n² divided by the
alphabet size. On a simultaneous collision the count is n².
-/

noncomputable section

namespace Pythagorean.Recovery

open Finset

variable {n : ℕ} {G : Type} [Fintype G]

open scoped Classical in
def sameValue (a b : G) : ℝ := if a = b then 1 else 0

def collisions (x : Fin n → G) : ℝ := ∑ i, ∑ j, sameValue (x i) (x j)

theorem collision_energy (x : Fin n → G) :
    collisions x = ∑ b : G, (∑ i, sameValue (x i) b)^2 := by
  classical
  have hh (a b : G) : (∑ g : G, sameValue a g * sameValue b g) = sameValue a b := by
    rw [sum_eq_single a]
    · simp [sameValue,eq_comm]
    · intro g _ hn
      simp [sameValue,Ne.symm hn]
    · simp
  simp only [sq,sum_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [hh]
  simp [sameValue,eq_comm]

theorem collision_lower [Nonempty G] (x : Fin n → G) :
    (n:ℝ)^2 / Fintype.card G ≤ collisions x := by
  classical
  let a := fun b => ∑ i, sameValue (x i) b
  let k := (Fintype.card G : ℝ)
  have hk : 0 < k := by unfold k; positivity
  have hs : ∑ b, a b = (n:ℝ) := by
    unfold a
    rw [sum_comm]
    simp [sameValue]
  have h₀ : 0 ≤ ∑ b, (k * a b - n)^2 := sum_nonneg fun _ _ => sq_nonneg _
  have h₁ : 0 ≤ k^2 * (∑ b, (a b)^2) - 2*k*n * (∑ b, a b) + k*n^2 := by
    calc
      _ ≤ ∑ b, (k*a b - n)^2 := h₀
      _ = ∑ b, (k^2 * (a b)^2 - 2*k*n*a b + (n:ℝ)^2) :=
        sum_congr rfl fun _ _ => by ring
      _ = _ := by
        rw [sum_add_distrib,sum_sub_distrib,← mul_sum,← mul_sum,sum_const,card_univ,nsmul_eq_mul]
  rw [hs] at h₁
  rw [collision_energy,div_le_iff₀ hk]
  change (n:ℝ)^2 ≤ (∑ b, (a b)^2)*k
  apply le_of_mul_le_mul_left _ hk
  linarith

omit [Fintype G] in
theorem collision_hit (x : Fin n → G) (a : G) (h : ∀ i, x i = a) :
    collisions x = (n:ℝ)^2 := by
  simp [collisions,h,sameValue,sq]

end Pythagorean.Recovery
