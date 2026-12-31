import Pythagorean.FirstPacking
import Pythagorean.RootCount

/-!
# Probability of a prime striking any of the three entries
-/

noncomputable section

namespace Pythagorean.Concentration

open Filter

def Hits (p : ℕ) (a : Param) := p ∣ a.first ∨ p ∣ a.second ∨ p ∣ a.third

variable {N p : ℕ}

theorem hit_union (g : Grid) :
    avg (fun x : Grid.Square N => flag (Hits p (g.shape x))) ≤
      avg (fun x : Grid.Square N => first_indicator g p x) +
      avg (fun x : Grid.Square N => Form.split.indicator g p x) +
      avg (fun x : Grid.Square N => Form.norm.indicator g p x) := by
  rw [← avg_add,← avg_add]
  apply avg_mono
  intro x
  simp only [flag,Hits,first_indicator,Form.indicator,Form.value]
  by_cases ha : p ∣ (g.shape x).first <;> by_cases hb : p ∣ (g.shape x).second <;>
    by_cases hc : p ∣ (g.shape x).third <;> norm_num [ha,hb,hc]

variable [Fact p.Prime] (hp : 2 < p) (g : Grid) (hu : p.Coprime g.Q)

theorem form_small (f : Form) (hu : p.Coprime g.Q) (hb : p^2 ≤ N+1) :
    avg (fun x : Grid.Square N => f.indicator g p x) ≤ 5 / (p:ℝ) := by
  have h := f.pair_law (N := N) g hu
    ((Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) p).trans hb)
  have hd := f.prime_density (p := p)
  have hr : 3 * (p:ℝ) / (N+1) ≤ 3 / (p:ℝ) := by
    have ht : (p:ℝ)^2 ≤ (N:ℝ)+1 := by exact_mod_cast hb
    have hn : 0 < p := (Fact.out : p.Prime).pos
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have he := (le_abs_self _).trans h
  simp only [div_eq_mul_inv] at he hr hd ⊢
  linarith

include hp hu in
theorem hit_small (hb : p^2 ≤ N+1) :
    avg (fun x : Grid.Square N => flag (Hits p (g.shape x))) ≤ 26 / (p:ℝ) := by
  have h : p ≤ N+1 := (Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) p).trans hb
  have ht := (first_packed (N := N) hp g hu).trans
    (split_bound (M := 1) (by omega) (by omega))
  norm_num [packing] at ht
  refine (hit_union g).trans ?_
  have h₁ := form_small g Form.split hu hb
  have h₂ := form_small g Form.norm hu hb
  simp only [div_eq_mul_inv] at ht h₁ h₂ ⊢
  linarith

include hp hu in
theorem hit_large (N : ℕ) :
    avg (fun x : Grid.Square N => flag (Hits p (g.shape x))) ≤ 3 * packing g.size / p := by
  refine (hit_union g).trans ?_
  have ha := first_bound (N := N) hp g hu
  have hb := Form.split.large_prime_bound (N := N) g hu
  have hc := Form.norm.large_prime_bound (N := N) g hu
  rw [mul_div_assoc]
  linarith

end Pythagorean.Concentration

