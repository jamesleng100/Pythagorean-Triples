import Pythagorean.PhaseLog

/-!
# Truncating the valuation on primes below the eighth root

The centering uses the exact residue densities, independent of the
rectangle. A prime square costs at most four in squared chord length.
-/

noncomputable section

namespace Pythagorean.Concentration.ShapeForm

open Sieve Finset

variable (f : ShapeForm)

def center (θ : ℕ → ℝ) (Y N : ℕ) := ∑ p ∈ band Y (root N), θ p * f.prob p

def fluctuation (θ : ℕ → ℝ) (g : Grid) (Y : ℕ) {N : ℕ} (x : Grid.Square N) :=
  ∑ p ∈ band Y (root N), θ p * (f.indicator g p x - f.prob p)

def repeats (g : Grid) (Y : ℕ) {N : ℕ} (x : Grid.Square N) :=
  ∑ p ∈ band Y (root N), f.indicator g (p^2) x

def error (χ : D →* Circle) (g : Grid) (Y : ℕ) {N : ℕ} (x : Grid.Square N) :=
  ‖(stripped χ Y (f.value (g.shape x)) : ℂ) - wave (f.center (angle χ) Y N)‖

variable {g : Grid} {Y N : ℕ}

theorem center_eq (θ : ℕ → ℝ) (x : Grid.Square N)
    (h : ∀ p ∈ band Y (root N), ¬ p^2 ∣ f.value (g.shape x)) :
    amount θ (band Y (root N)) (f.value (g.shape x)) - f.center θ Y N =
      f.fluctuation θ g Y x := by
  unfold fluctuation center amount
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun p hp => ?_
  rw [mul_sub,indicator]
  by_cases hd : p ∣ f.value (g.shape x)
  · have he := ord_of_dvd (e := 1) (band_member.mp hp).1 (f.value_pos (g.shape x))
      (by rwa [pow_one]) (h p hp)
    simp [he,flag,hd]
  · simp [Nat.factorization_eq_zero_of_not_dvd hd,flag,hd]

theorem chord_error (χ : D →* Circle) (hy : Y ≤ root N) (hu : 2*g.size^2 ≤ N+1)
    (x : Grid.Square N) :
    f.error χ g Y x ^ 2 ≤
      2 * f.fluctuation (angle χ) g Y x ^ 2 +
      2 * amount (angle χ) (big N) (f.value (g.shape x)) ^ 2 + 4 * f.repeats g Y x := by
  unfold error
  have hr (p : ℕ) (_ : p ∈ band Y (root N)) :
      0 ≤ f.indicator g (p^2) x := (flag_bounds _).1
  by_cases h : ∀ p ∈ band Y (root N), ¬ p^2 ∣ f.value (g.shape x)
  · have hl : root N ≤ upper N :=
      ((Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) _).trans (root_square N)).trans
        (Nat.le_self_pow (by decide : (3:ℕ) ≠ 0) _)
    rw [stripped_phase χ (f.value_pos _) (f.within_cutoff g hu x) (hy.trans hl),
      amount_split hy hl]
    refine (pow_le_pow_left₀ (norm_nonneg _) (arc_upper _ _) 2).trans ?_
    rw [sq_abs,add_sub_right_comm,f.center_eq _ x h]
    have hs : 0 ≤ f.repeats g Y x := sum_nonneg hr
    unfold big
    nlinarith [sq_nonneg (f.fluctuation (angle χ) g Y x -
      amount (angle χ) (band (root N) (upper N)) (f.value (g.shape x)))]
  · push Not at h
    obtain ⟨p,hp,hd⟩ := h
    have h₁ : 1 ≤ f.repeats g Y x := by
      refine le_trans ?_ (single_le_sum hr hp)
      simp [indicator,flag,hd]
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans ?_
    rw [Circle.norm_coe,wave_norm]
    nlinarith [sq_nonneg (f.fluctuation (angle χ) g Y x),
      sq_nonneg (amount (angle χ) (big N) (f.value (g.shape x)))]

end Pythagorean.Concentration.ShapeForm

