import Pythagorean.FHSlope

/-!
# Ordinary rational arcs from the cyclic support condition
-/

noncomputable section

namespace Pythagorean.Cube.FH

open Filter Finset Sieve Concentration
open scoped Topology ComplexConjugate

open Fejer
variable {Q W M R : ℕ} [Fact M.Prime]

/-- Distance on the circle from a fraction of denominator Q. -/
def Arc (Q R : ℕ) (a : ZMod M) : Prop :=
  ∃ p : ℕ, p < Q ∧ ∃ z : ℤ, |(a.val:ℝ)/M - (p:ℝ)/Q - z| ≤ (R:ℝ)/M

theorem near_multiple (n : ℕ) (h : n % M < W ∨ M - n % M < W) :
    ∃ b : ℕ, |(n:ℝ) - (M:ℝ)*b| ≤ W := by
  have h₁ := Nat.mod_add_div n M
  have h₂ := Nat.mod_lt n (Fact.out : M.Prime).pos
  rcases h with h|h
  · refine ⟨n/M,?_⟩
    have he : (n:ℝ) - (M:ℝ)*((n/M:ℕ):ℝ) = ((n%M:ℕ):ℝ) := by
      rw [sub_eq_iff_eq_add]
      exact_mod_cast h₁.symm
    rw [he,abs_of_nonneg (by positivity)]
    exact_mod_cast h.le
  refine ⟨n/M+1,?_⟩
  rw [abs_sub_comm]
  have he : (M:ℝ)*((n/M+1:ℕ):ℝ) - n = ((M - n%M:ℕ):ℝ) := by
    rw [sub_eq_iff_eq_add]
    exact_mod_cast (show M * (n/M+1) = M - n%M + n by rw [Nat.mul_add,Nat.mul_one]; omega)
  rw [he,abs_of_nonneg (by positivity)]
  exact_mod_cast h.le

theorem arc_of_length (hQ : 0 < Q) (hW : W ≤ R) (a : ZMod M)
    (ha : Fejer.length ((Q:ZMod M)*a) < W) : Arc Q R a := by
  have hm := (Fact.out : M.Prime).pos
  have he : (Q*a.val)%M = ((Q:ZMod M)*a).val := by
    rw [← ZMod.val_natCast,Nat.cast_mul,ZMod.natCast_zmod_val]
  have hn : (Q*a.val)%M < W ∨ M - (Q*a.val)%M < W := by
    rw [he]
    rcases min_lt_iff.mp ha with h|h
    · exact Or.inl h
    by_cases hz : (Q:ZMod M)*a = 0
    · left
      simpa only [hz,neg_zero] using h
    haveI : NeZero ((Q:ZMod M)*a) := ⟨hz⟩
    right
    rwa [ZMod.val_neg_of_ne_zero] at h
  obtain ⟨b,hb⟩ := near_multiple _ hn
  refine ⟨b%Q,Nat.mod_lt _ hQ,((b/Q:ℕ):ℤ),?_⟩
  have ht : ((b%Q:ℕ):ℝ) + Q*((b/Q:ℕ):ℝ) = (b:ℝ) := by exact_mod_cast Nat.mod_add_div b Q
  have hr : (a.val:ℝ)/M - ((b%Q:ℕ):ℝ)/Q - (↑((b/Q:ℕ):ℤ):ℝ) =
      (((Q*a.val:ℕ):ℝ) - M*(b:ℝ)) / (M*Q) := by
    rw [Int.cast_natCast,Nat.cast_mul,← ht]
    field_simp
    ring
  rw [hr,abs_div,abs_of_pos (by positivity : (0:ℝ) < M*Q),mul_comm (M:ℝ) (Q:ℝ),← div_div]
  exact div_le_div_of_nonneg_right
    ((div_le_self (abs_nonneg _) (by exact_mod_cast hQ : (1:ℝ) ≤ Q)).trans
      (hb.trans (by exact_mod_cast hW))) (by positivity)

theorem spectral_arc (hQ : 0 < Q) (hz : (Q:ZMod M) ≠ 0) (hw : 2*W ≤ M)
    (hr : W ≤ R) (a : ZMod M) (h : Fejer.fourier (weight Q W) a ≠ 0) : Arc Q R a :=
  arc_of_length hQ hr a (support hz hw a h)

end Pythagorean.Cube.FH

