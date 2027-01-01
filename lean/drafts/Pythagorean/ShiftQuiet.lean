import Pythagorean.ShiftCoprime
import Pythagorean.ShiftInterval

/-!
# Small residue sums for the corrected remainder
-/

noncomputable section

namespace Pythagorean.Cube

open Sieve Concentration Finset Filter
open scoped Topology ComplexConjugate

namespace Shift

variable {I : Type} [Fintype I] [Nonempty I] {A N H Q : ℕ} {b : I → ℕ} {δ : ℝ}

theorem sum_mean {J : Type} (s : Finset J) (f : J → I → ℂ) :
    ∑ n ∈ s, cmean (f n) = cmean fun i => ∑ n ∈ s, f n i := by
  simp only [cmean,← Finset.sum_div]
  rw [sum_comm]

def moved (b : I → ℕ) (χ : D →* Circle) (n : ℕ) :=
  cmean fun i => raw χ (n - b i)

def Stable (A : ℕ) (b : I → ℕ) (δ : ℝ) :=
  ∀ a ∈ Icc 1 A, ∀ f : ℕ → ℂ, (∀ n, ‖f n‖ ≤ 1) →
    ‖cmean (fun i => f (a * b i)) - cmean (fun i => f (b i))‖ ≤ δ

theorem repair_error (hs : Stable A b δ) (ha : 0 < A) (χ : D →* Circle) (n : ℕ) :
    ‖(raw χ n - moved b χ n) - 2 * repair A b χ n‖ ≤ δ := by
  have h : Nat.gcd n A ∈ Icc 1 A := mem_Icc.mpr ⟨Nat.gcd_pos_of_pos_right n ha,
    Nat.le_of_dvd ha (Nat.gcd_dvd_right _ _)⟩
  refine le_trans (le_of_eq (congrArg norm ?_)) (hs _ h (fun x => raw χ (n-x))
    (fun _ => raw_bound _ _))
  unfold repair moved
  ring

theorem quiet (hs : Stable A b δ) (hd : 0 ≤ δ) (hb : ∀ i, b i ≤ H)
    (he : 2*(H:ℝ) + N*δ ≤ (Q:ℝ)⁻¹*N) (χ : D →* Circle) (ha : 0 < A)
    (q : ℕ) (hq : ∀ i, q ∣ b i) : Quiet (repair A b χ) 1 N q ((Q:ℝ)⁻¹*N) := by
  intro a v h₁ h₂ h₃ t ht
  let s := (Ico a v).filter (fun n => n % q = t)
  let g (n : ℕ) := raw χ n - moved b χ n
  have h₄ : ‖∑ n ∈ s, g n‖ ≤ 2*H := by
    have hu (n : ℕ) : g n = cmean (fun i => raw χ n - raw χ (n-b i)) := by
      rw [Sieve.mean_sub,Sieve.mean_const]
      rfl
    simp_rw [hu]
    rw [sum_mean]
    exact Sieve.mean_bound fun i => (residue_sum χ (hq i) h₂ t).trans
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hb i)) (by norm_num))
  have h₅ : ‖∑ n ∈ s, (g n - 2 * repair A b χ n)‖ ≤ N*δ := by
    have hcard : s.card ≤ N :=
      (card_filter_le _ _).trans (by rw [Nat.card_Ico]; omega)
    refine (norm_sum_le _ _).trans ((sum_le_sum (fun n _ => repair_error hs ha χ n)).trans ?_)
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) hd
  rw [sum_sub_distrib,← Finset.mul_sum,norm_sub_rev] at h₅
  have h := (norm_le_norm_sub_add (2*∑ n ∈ s, repair A b χ n) _).trans (add_le_add h₅ h₄)
  rw [norm_mul,Complex.norm_ofNat] at h
  change ‖∑ n ∈ s, repair A b χ n‖ ≤ _
  linarith only [he,h,norm_nonneg (∑ n ∈ s, repair A b χ n)]

end Shift
end Pythagorean.Cube

