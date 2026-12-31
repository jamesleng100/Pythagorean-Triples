import Pythagorean.FiniteMean

/-!
# Centered indicators with an approximately independent residue law
-/

noncomputable section

namespace Pythagorean.Concentration

open Finset

variable {I : Type} [Fintype I] [Nonempty I]

theorem centered_formula (a b : ℝ) (f g : I → ℝ) :
    avg (fun i => (f i - a) * (g i - b)) =
      (avg (fun i => f i * g i) - a*b) - b*(avg f - a) - a*(avg g - b) := by
  have he (i) : (f i-a)*(g i-b) = (f i*g i-a*b)-b*(f i-a)-a*(g i-b) := by ring
  simp only [he,avg_sub,avg_const,avg_mul]

theorem covariance_error {a b ε : ℝ} {f g : I → ℝ}
    (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hf : |avg f - a| ≤ ε) (hg : |avg g - b| ≤ ε)
    (hh : |avg (fun i => f i * g i) - a*b| ≤ ε) :
    |avg (fun i => (f i - a) * (g i - b))| ≤ 3*ε := by
  rw [centered_formula]
  have hm (z x : ℝ) (hz : |z| ≤ 1) (hx : |x| ≤ ε) : |z*x| ≤ ε := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hz).trans hx
  have h₁ := hm b _ hb hf
  have h₂ := hm a _ ha hg
  exact (abs_sub _ _).trans ((add_le_add ((abs_sub _ _).trans
    (add_le_add hh h₁)) h₂).trans_eq (by ring))

theorem square_flag_estimate {a ε : ℝ} {f : I → ℝ}
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hf : |avg f - a| ≤ ε)
    (h : ∀ i, 0 ≤ f i ∧ f i ≤ 1) :
    avg (fun i => (f i-a)*(f i-a)) ≤ 2*a + ε := by
  have hw : avg (fun i => (f i-a)*(f i-a)) ≤ avg (fun i => f i + a) :=
    avg_mono fun i => by nlinarith [(h i).1,(h i).2]
  rw [avg_add,avg_const] at hw
  linarith [(abs_le.mp hf).2]

omit [Nonempty I] in
theorem centered_small_bound {J : Type} [DecidableEq J] (s : Finset J) (f : J → I → ℝ)
    (c d : J → ℝ) (B ε : ℝ)
    (hc : ∀ j ∈ s, |c j| ≤ B) (he : 0 ≤ ε)
    (hd : ∀ j ∈ s, avg (fun i => f j i * f j i) ≤ d j + 3*ε)
    (ho : ∀ j ∈ s, ∀ k ∈ s, j ≠ k → |avg (fun i => f j i * f k i)| ≤ 3*ε) :
    avg (fun i => (∑ j ∈ s, c j * f j i)^2) ≤
      (∑ j ∈ s, (c j)^2 * d j) + (s.card:ℝ)^2 * (B^2 * (3*ε)) := by
  let a := B^2 * (3*ε)
  have hb (j) (hj : j ∈ s) (k) (hk : k ∈ s) :
      c j*c k * avg (fun i => f j i * f k i) ≤
        (if j = k then (c j)^2*d j else 0) + a := by
    have hx := mul_le_mul (hc j hj) (hc k hk) (abs_nonneg _) ((abs_nonneg _).trans (hc j hj))
    by_cases h : j = k
    · subst k
      rw [if_pos rfl]
      have hz : c j ^ 2 ≤ B ^ 2 := by
        rw [← sq,← sq,sq_abs] at hx
        exact hx
      have hh := mul_le_mul_of_nonneg_left (hd j hj) (sq_nonneg (c j))
      unfold a
      nlinarith
    · rw [if_neg h,zero_add]
      refine (le_abs_self _).trans ?_
      rw [abs_mul,abs_mul]
      exact mul_le_mul (by simpa only [sq] using hx) (ho j hj k hk h)
        (abs_nonneg _) (sq_nonneg B)
  have heq (i) : (∑ j ∈ s, c j * f j i)^2 =
      ∑ j ∈ s, ∑ k ∈ s, (c j*c k) * (f j i * f k i) := by
    rw [sq,Finset.sum_mul]
    refine sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  simp only [heq,avg_sum,avg_mul]
  refine (sum_le_sum fun j hj => sum_le_sum fun k hk => hb j hj k hk).trans_eq ?_
  simp [sum_add_distrib,a]
  ring

end Pythagorean.Concentration
