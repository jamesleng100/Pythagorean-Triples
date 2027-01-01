import Pythagorean.ShapeForm
import Pythagorean.Covariance

/-!
# Variance on a finite family of small primes, and square divisibility
-/

noncomputable section

namespace Pythagorean.Concentration

open Finset

def boundary (H N : ℕ) : ℝ := 3 * (H:ℝ)^2 / (N+1)

structure Range (g : Grid) (N H : ℕ) (s : Finset ℕ) : Prop where
  small : H ^ 2 ≤ N+1
  prime : ∀ p ∈ s, Nat.Prime p
  odd : ∀ p ∈ s, 2 < p
  units : ∀ p ∈ s, Nat.Coprime p g.Q
  size : ∀ p ∈ s, p ≤ H

namespace ShapeForm

variable {g : Grid} {N H : ℕ} {s : Finset ℕ} (f : ShapeForm)

def prob (f : ShapeForm) (p : ℕ) := if h : p = 0 then (0:ℝ) else
  let _ : NeZero p := ⟨h⟩
  f.density p

theorem prob_eq (p : ℕ) [NeZero p] : f.prob p = f.density p := by
  rw [prob,dif_neg (NeZero.ne p)]

theorem bounded_error (h : Range g N H s) {p : ℕ} (hp : p ∈ s) :
    |avg (fun x : Grid.Square N => f.indicator g p x) - f.prob p| ≤ boundary H N := by
  have : Fact p.Prime := ⟨h.prime p hp⟩
  have hs : p ≤ H^2 := (h.size p hp).trans (Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) _)
  rw [f.prob_eq]
  refine (f.pair_law g (h.units p hp) (hs.trans h.small)).trans ?_
  unfold boundary
  gcongr
  exact_mod_cast hs

theorem variance_small (h : Range g N H s) (c : ℕ → ℝ) (B : ℝ)
    (hc : ∀ p ∈ s, |c p| ≤ B) :
    avg (fun x : Grid.Square N => (∑ p ∈ s, c p * (f.indicator g p x - f.prob p))^2) ≤
      (∑ p ∈ s, (c p)^2 * (4/p)) + (s.card:ℝ)^2 * (B^2 * (3*boundary H N)) := by
  have he : 0 ≤ boundary H N := by unfold boundary; positivity
  refine centered_small_bound s (fun p x => f.indicator g p x - f.prob p) c
    (fun p => 4 / p) B _ hc he ?_ ?_
  · intro p hp
    have : Fact p.Prime := ⟨h.prime p hp⟩
    have hu := f.bounded_error h hp
    rw [f.prob_eq] at hu ⊢
    have hb := f.density_bounds p
    refine (square_flag_estimate hb.1 hb.2 hu (fun i => flag_bounds _)).trans ?_
    have hh := f.prime_density (p := p)
    have hd : 2*(2/(p:ℝ)) = 4/p := by ring
    linarith
  · intro p hp q hq hn
    have : Fact p.Prime := ⟨h.prime p hp⟩
    have : Fact q.Prime := ⟨h.prime q hq⟩
    have h₁ := f.density_bounds p
    have h₂ := f.density_bounds q
    refine covariance_error (by rw [f.prob_eq,abs_of_nonneg h₁.1]; exact h₁.2)
      (by rw [f.prob_eq,abs_of_nonneg h₂.1]; exact h₂.2)
      (f.bounded_error h hp) (f.bounded_error h hq) ?_
    have heq : p.Coprime q := (Nat.coprime_primes (h.prime _ hp) (h.prime _ hq)).mpr hn
    have hs : p*q ≤ H^2 := by rw [sq]; exact Nat.mul_le_mul (h.size p hp) (h.size q hq)
    rw [f.prob_eq,f.prob_eq]
    refine (f.joint_law g heq ((h.units p hp).mul_left (h.units q hq)) (hs.trans h.small)).trans ?_
    unfold boundary
    gcongr
    exact_mod_cast hs

theorem square_error (h : Range g N H s) {p : ℕ} (hp : p ∈ s) :
    avg (fun x : Grid.Square N => f.indicator g (p^2) x) ≤ 3 / (p:ℝ)^2 + boundary H N := by
  have : Fact p.Prime := ⟨h.prime p hp⟩
  have hs := Nat.pow_le_pow_left (h.size _ hp) 2
  have hh := (abs_le.mp (f.pair_law g ((h.units p hp).pow_left 2) (hs.trans h.small))).2
  have hb : 3 * (↑(p^2):ℝ) / (N+1) ≤ boundary H N := by
    unfold boundary
    gcongr
    exact_mod_cast hs
  exact (sub_le_iff_le_add'.mp hh).trans (add_le_add (f.square_density (h.odd _ hp)) hb)

end ShapeForm

end Pythagorean.Concentration
