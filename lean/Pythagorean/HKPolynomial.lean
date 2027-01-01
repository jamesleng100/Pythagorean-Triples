import Pythagorean.HKDifference

/-!
# Dilation collisions of polynomial sequences force a nonzero return to the constant term
-/

noncomputable section

namespace Pythagorean.Cube.Scale

open Filter Finset Sieve Concentration
open scoped Topology ComplexConjugate

variable {S : Scale}

namespace Poly

variable {H : Type} [AddCommGroup H]

theorem annihilator (n : ℕ) (f : ℕ → H) (hz : f 0 = 0)
    (h : ∀ x, diff (n+1) f x = 0) {p q : ℕ} (hp : p < q)
    (he : ∀ x, f (p*x) = f (q*x)) :
    ∃ r : ℕ, 0 < r ∧ ∀ x, r • f x = 0 := by
  induction n generalizing f with
  | zero =>
    exact ⟨1,one_pos,fun x => by rw [one_smul]; exact (diff_top h x).trans hz⟩
  | succ n ih =>
    let r := q^(n+1) - p^(n+1)
    have ht : p^(n+1) < q^(n+1) := Nat.pow_lt_pow_left hp (Nat.succ_ne_zero n)
    have hr : 0 < r := Nat.sub_pos_of_lt ht
    have ha : r • diff (n+1) f 0 = 0 := by
      have h₁ := leading (diff_top h) p 0 0
      have h₂ := leading (diff_top h) q 0 0
      simp only [zero_add,he] at h₁ h₂
      have he' := h₂.symm.trans h₁
      have hu := congrArg (fun k : ℕ => k • diff (n+1) f 0) (Nat.sub_add_cancel ht.le)
      change (r + p^(n+1)) • diff (n+1) f 0 = q^(n+1) • diff (n+1) f 0 at hu
      rw [add_smul,he'] at hu
      exact add_right_cancel (hu.trans (zero_add _).symm)
    obtain ⟨s,hs,he'⟩ := ih (fun x => r • f x) (by rw [hz,smul_zero])
      (fun x => by rw [rescale,diff_top h x,ha]) (fun x => by rw [he x])
    exact ⟨s*r,mul_pos hs hr,fun x => by rw [← mul_smul]; exact he' x⟩

theorem period (n : ℕ) (f : ℕ → H) (h : ∀ x, diff (n+1) f x = 0)
    {r : ℕ} (hr : ∀ x, r • f x = 0) (x : ℕ) :
    f (x + r^n) = f x := by
  induction n generalizing f x with
  | zero =>
    exact (diff_top h _).trans (diff_top h x).symm
  | succ n ih =>
    have hg := ih (jump f) (fun y => by rw [← diff_right]; exact h _)
      (fun y => by rw [jump,smul_sub,hr,hr,sub_self])
    have hh (a : ℕ) : f (a+r^n) - f a = f (0+r^n) - f 0 := by
      induction a with
      | zero => rfl
      | succ a iha =>
        have ht := hg a
        rw [jump,jump,add_right_comm a] at ht
        rw [← iha]
        have hu := sub_eq_iff_eq_add.mp ht
        rw [hu]
        abel
    have hi (k : ℕ) : f (x+k*r^n) = f x + k • (f (0+r^n) - f 0) := by
      induction k with
      | zero => simp
      | succ k ihk =>
        rw [Nat.succ_mul,← add_assoc,sub_eq_iff_eq_add.mp (hh (x+k*r^n)),ihk,succ_nsmul]
        abel
    rw [pow_succ',hi,smul_sub,hr,hr,sub_self,add_zero]

theorem repetition (n : ℕ) (f : ℕ → H) (hz : f 0 = 0)
    (h : ∀ x, diff (n+1) f x = 0) {p q : ℕ} (hp : p < q)
    (he : ∀ x, f (p*x) = f (q*x)) :
    ∃ r : ℕ, 0 < r ∧ f r = 0 := by
  obtain ⟨r,hr,hh⟩ := annihilator n f hz h hp he
  refine ⟨r^n,pow_pos hr n,?_⟩
  simpa only [zero_add,hz] using period n f h hh 0

end Poly

end Pythagorean.Cube.Scale

