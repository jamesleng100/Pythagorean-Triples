import Pythagorean.SimpleImage

/-!
# Detecting a nontrivial commutator on the simple quotient

If an operator has order prime to the characteristic on the labels,
its geometric sum kills their differences. An identity action on a
simple image of those differences would annihilate a nonzero label
by an invertible integer.
-/

noncomputable section

namespace Pythagorean.Projective

open Finset

variable {R M N : Type} [Ring R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] {c : R} {n : ℕ} {x z t : M} {x' z' t' : N}

theorem difference_sum (c : R) (n : ℕ) (x : M) :
    (∑ i ∈ range n, c^i) • (c • x - x) = c^n • x - x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,add_smul,ih,smul_sub,← mul_smul,pow_succ]
    abel

theorem sum_identity (h : ∀ v : N, c • v = v) (v : N) (n : ℕ) :
    (∑ i ∈ range n, c^i) • v = (n:R) • v := by
  have he (i : ℕ) : c^i • v = v := by
    induction i with
    | zero => rw [pow_zero,one_smul]
    | succ i ih => rw [pow_succ,mul_smul,h,ih]
  rw [Finset.sum_smul]
  simp only [he,sum_const,card_range,Nat.cast_smul_eq_nsmul]

theorem ImageOf.nontrivial_action
    (hi : ImageOf R (c • x - x) (c • z - z) (c • t - t) x' z' t')
    (hn : IsUnit (n:R)) (hx : c^n • x = x) (hz : c^n • z = z) (ht : c^n • t = t) :
    ¬ ∀ v : N, c • v = v := by
  intro he
  let r := ∑ i ∈ range n, c^i
  have h₁ := hi.relations r 0 0 (by simp [r,difference_sum,hx])
  have h₂ := hi.relations 0 r 0 (by simp [r,difference_sum,hz])
  have h₃ := hi.relations 0 0 r (by simp [r,difference_sum,ht])
  simp only [zero_smul,zero_add,add_zero,r,sum_identity he] at h₁ h₂ h₃
  have hh (v : N) (hv : (n:R) • v = 0) : v = 0 := by
    obtain ⟨u,hu⟩ := hn
    rw [← hu] at hv
    have h := congrArg (fun y : N => (↑(u⁻¹):R) • y) hv
    change (↑(u⁻¹):R) • (u:R) • v = (↑(u⁻¹):R) • (0:N) at h
    rwa [← mul_smul,Units.inv_mul,one_smul,smul_zero] at h
  exact hi.active.elim (fun h => h (hh _ h₁))
    (fun h => h.elim (fun hz' => hz' (hh _ h₂)) (fun ht' => ht' (hh _ h₃)))

end Pythagorean.Projective
