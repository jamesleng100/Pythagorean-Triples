import Pythagorean.LargePrime

/-!
# The two coordinate lines for the first leg
-/

noncomputable section

namespace Pythagorean.Concentration

open scoped Classical

variable {p N : ℕ} [Fact p.Prime]

theorem first_split {a : Param} (hp : 2 < p) (h : p ∣ a.first) : p ∣ a.m ∨ p ∣ a.n := by
  have h' : p ∣ 2 * (a.m * a.n) := by rw [← mul_assoc]; exact h
  have ht := (Fact.out : p.Prime)
  exact ht.dvd_mul.mp ((ht.dvd_mul.mp h').resolve_left
    (Nat.not_dvd_of_pos_of_lt (by decide) hp))

def first_indicator (g : Grid) (p : ℕ) (x : Grid.Square N) :=
  flag (p ∣ (g.shape x).first)

theorem first_packed (hp : 2 < p) (g : Grid) (hu : p.Coprime g.Q) :
    avg (fun x : Grid.Square N => first_indicator g p x) ≤
      2 * ((↑(N/p) : ℝ)+1) * ((N:ℝ)+1) / ((N:ℝ)+1)^2 := by
  let code := fun x : Grid.Square N =>
    if p ∣ g.m x then (true,chunk p x.1,x.2) else (false,chunk p x.2,x.1)
  have hi (x y : Grid.Square N) (hx : p ∣ (g.shape x).first)
      (hy : p ∣ (g.shape y).first) (he : code x = code y) : x = y := by
    by_cases h₁ : p ∣ g.m x <;> by_cases h₂ : p ∣ g.m y <;>
      simp [code,h₁,h₂] at he
    · exact Prod.ext (chunk_eq he.1 (linear_eq hu
        (h₁.modEq_zero_nat.trans h₂.modEq_zero_nat.symm))) he.2
    · have hx' : p ∣ g.n x := (first_split hp hx).resolve_left h₁
      have hy' : p ∣ g.n y := (first_split hp hy).resolve_left h₂
      exact Prod.ext he.2 (chunk_eq he.1 (linear_eq hu
        (hx'.modEq_zero_nat.trans hy'.modEq_zero_nat.symm)))
  refine (packed _ code hi).trans_eq ?_
  simp [Grid.Square,sq,mul_assoc]

theorem first_bound (hp : 2 < p) (g : Grid) (hu : p.Coprime g.Q) :
    avg (fun x : Grid.Square N => first_indicator g p x) ≤ packing g.size / p := by
  by_cases he : ∃ x : Grid.Square N, p ∣ (g.shape x).first
  · obtain ⟨x,hx⟩ := he
    have hh : p ≤ g.size*(N+1) := by
      apply le_trans _ (g.shape_bound x)
      rcases first_split hp hx with hm|hn
      · exact Nat.le_of_dvd (lt_trans (g.n_pos x) (g.m_gt_n x)) hm
      · exact (Nat.le_of_dvd (g.n_pos x) hn).trans (g.m_gt_n x).le
    refine (first_packed hp g hu).trans (split_bound (by omega) ?_)
    rw [mul_assoc]
    omega
  push Not at he
  simp only [first_indicator,flag,if_neg (he _),avg_const]
  unfold packing
  positivity

end Pythagorean.Concentration

