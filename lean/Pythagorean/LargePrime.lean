import Pythagorean.RootLines

/-!
# Grid-dependent bounds for divisibility by a single large prime
-/

noncomputable section

namespace Pythagorean.Concentration

open Filter

theorem mesh {p : ℕ} (hp : 0 < p) :
    ∃ r : ℕ, 0 < r ∧ 2*(r-1)^2 < p ∧ p ≤ 2*r^2 := by
  let b := (p-1)/2
  have h₁ := Nat.sqrt_le' b
  have h₂ := Nat.lt_succ_sqrt' b
  refine ⟨b.sqrt+1,Nat.succ_pos _,?_,?_⟩
  · rw [Nat.add_sub_cancel]
    unfold b at *
    omega
  · change p ≤ 2*(b.sqrt.succ)^2
    unfold b at *
    omega

def packing (M : ℕ) := 8*(1+(M:ℝ)^2)

theorem norm_bound {p M N r : ℕ} (hp : 0 < p) (hr : p ≤ 2*r^2)
    (hb : p ≤ 2*(M*(N+1))^2) :
    2 * ((↑(N/r):ℝ)+1)^2 / ((N:ℝ)+1)^2 ≤ packing M / p := by
  have ht : (p:ℝ) * (↑(N/r):ℝ)^2 ≤ 2 * ((N:ℝ)+1)^2 := by
    have hh : p * (N/r)^2 ≤ 2 * (N+1)^2 := by
      calc
        _ ≤ (2*r^2)*(N/r)^2 := Nat.mul_le_mul_right _ hr
        _ = 2 * (r*(N/r))^2 := by rw [mul_pow,mul_assoc]
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
          ((Nat.mul_div_le N r).trans (Nat.le_succ _)) 2)
    exact_mod_cast hh
  have hb' : (p:ℝ) ≤ 2 * ((M:ℝ)*(N+1))^2 := by exact_mod_cast hb
  have hx := mul_nonneg (Nat.cast_nonneg (α := ℝ) p) (sq_nonneg ((↑(N/r):ℝ)-1))
  rw [div_le_div_iff₀ (by positivity) (by positivity),packing]
  nlinarith

theorem split_bound {p M N : ℕ} (hp : 0 < p) (hb : p ≤ 2*M*(N+1)) :
    2 * ((↑(N/p):ℝ)+1) * ((N:ℝ)+1) / ((N:ℝ)+1)^2 ≤ packing M / p := by
  have ht : (p:ℝ) * (↑(N/p):ℝ) ≤ N := by exact_mod_cast Nat.mul_div_le N p
  have hb' : (p:ℝ) ≤ 2*(M:ℝ)*(N+1) := by exact_mod_cast hb
  have hh : 2 * ((↑(N/p):ℝ)+1) * p ≤ packing M * ((N:ℝ)+1) := by
    have h₁ : 2 + 4*(M:ℝ) ≤ packing M := by
      unfold packing
      nlinarith [sq_nonneg (2*(M:ℝ)-1)]
    have h₂ := mul_le_mul_of_nonneg_right h₁ (show 0 ≤ (N:ℝ)+1 by positivity)
    nlinarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right hh (show 0 ≤ (N:ℝ)+1 by positivity)]

namespace Form

variable (f : Form)

theorem value_le (a : Param) : f.value a ≤ 2*a.m^2 := by
  have h := a.sq_lt
  cases f <;> simp only [value,Param.second,Param.third] <;> omega

theorem large_prime_bound {p N : ℕ} [Fact p.Prime] (g : Grid) (hu : p.Coprime g.Q) :
    avg (fun x : Grid.Square N => f.indicator g p x) ≤ packing g.size / p := by
  have hp := (Fact.out : p.Prime)
  by_cases he : ∃ x : Grid.Square N, p ∣ f.value (g.shape x)
  · obtain ⟨x,hx⟩ := he
    let a := g.shape x
    have hm : a.m ≤ g.size * (N+1) := g.shape_bound x
    have hn := a.hnm
    cases f with
    | split =>
      have hh : p ∣ (a.m-a.n)*(a.m+a.n) := by
        have h : a.second = (a.m-a.n)*(a.m+a.n) := by
          rw [Param.second,Nat.sq_sub_sq,mul_comm]
        rw [← h]
        exact hx
      refine (split_packed g hu).trans (split_bound hp.pos ?_)
      rw [mul_assoc]
      rcases hp.dvd_mul.mp hh with h | h
      · have := Nat.le_of_dvd (Nat.sub_pos_of_lt hn) h
        omega
      · have := Nat.le_of_dvd (show 0 < a.m+a.n by omega) h
        omega
    | norm =>
      obtain ⟨r,hr,h₁,h₂⟩ := mesh hp.pos
      refine (norm_packed g hu hr h₁).trans (norm_bound hp.pos h₂ ?_)
      exact (Nat.le_of_dvd a.third_pos hx).trans
        (((Form.norm).value_le a).trans (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hm 2)))
  push Not at he
  simp only [indicator,flag,if_neg (he _),avg_const]
  unfold packing
  positivity

end Form

end Pythagorean.Concentration
