import Pythagorean.HKInverse

/-!
# Leading finite differences of a sequence with values in an abelian group
-/

noncomputable section

namespace Pythagorean.Cube.Scale

open Filter Finset Sieve Concentration
open scoped Topology ComplexConjugate

variable {S : Scale}

namespace Poly

variable {H : Type} [AddCommGroup H]

def jump (f : ℕ → H) (x : ℕ) := f (x+1) - f x
def diff (n : ℕ) (f : ℕ → H) : ℕ → H := jump^[n] f

theorem diff_left (n : ℕ) (f : ℕ → H) : diff (n+1) f = jump (diff n f) :=
  Function.iterate_succ_apply' _ _ _

theorem diff_right (n : ℕ) (f : ℕ → H) : diff (n+1) f = diff n (jump f) :=
  Function.iterate_succ_apply _ _ _

theorem diff_top {n : ℕ} {f : ℕ → H} (h : ∀ x, diff (n+1) f x = 0) (x : ℕ) :
    diff n f x = diff n f 0 := by
  induction x with
  | zero => rfl
  | succ x ih =>
    have hh := h x
    rw [diff_left,jump,sub_eq_zero] at hh
    exact hh.trans ih

theorem diff_sum (n : ℕ) (s : Finset ℕ) (f : ℕ → ℕ → H) (x : ℕ) :
    diff n (fun x => ∑ i ∈ s, f i x) x = ∑ i ∈ s, diff n (f i) x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    simp only [diff_left,jump,ih,sum_sub_distrib]

theorem leading {n : ℕ} {f : ℕ → H} {c : H} (h : ∀ x, diff n f x = c)
    (p a x : ℕ) : diff n (fun y => f (a+p*y)) x = (p^n) • c := by
  induction n generalizing f a with
  | zero =>
    rw [pow_zero,one_smul]
    exact h _
  | succ n ih =>
    have hn : ∀ x, diff n (jump f) x = c := by
      intro y
      rw [← diff_right]
      exact h _
    have he : jump (fun y => f (a+p*y)) =
        fun y => ∑ i ∈ range p, jump f ((a+i)+p*y) := by
      funext y
      have ht := sum_range_sub (fun i => f ((a+i)+p*y)) p
      simp only [jump,Nat.mul_succ,add_zero] at ht ⊢
      simpa only [show a+(p*y+p) = a+p+p*y by omega,show ∀ i, a+(i+1)+p*y = a+i+p*y+1 by
        intro i; omega] using ht.symm
    rw [diff_right,he,diff_sum]
    simp only [ih hn,sum_const,card_range,← mul_smul,pow_succ' p n]

theorem rescale (n r : ℕ) (f : ℕ → H) (x : ℕ) :
    diff n (fun y => r • f y) x = r • diff n f x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp only [diff_left,jump,ih,smul_sub]

end Poly

end Pythagorean.Cube.Scale

