import Pythagorean.LocalExperiment
import Pythagorean.LocalProducts
import Pythagorean.CubeAverage

/-!
# Transfer of the independent interval law across an exceptional set
-/

noncomputable section

namespace Pythagorean.Profiles

open Gaussian Principal Residues Sieve Concentration Pythagorean.Cube Finset
open scoped Classical

variable {N : ℕ} {τ : ℝ} {E : Finset ℕ} {G : Type} [CommGroup G]
    {T V : ℕ → G} {ψ : G →* Circle}

theorem interval_exception (hn : 0 < N) (he : (E.card:ℝ) ≤ τ*(2*N)) :
    avg (fun n : Interval N => flag (n.val ∈ E)) ≤ τ := by
  let ker (P : Interval N → Prop) := univ.filter P
  have hmem (P : Interval N → Prop) {x} (h : x ∈ ker P) : P x := (mem_filter.mp h).2
  let A := ker (fun n : Interval N => n.val ∈ E)
  have hc : A.card ≤ E.card := by
    refine card_le_card_of_injOn (fun n : Interval N => n.val) ?_
      (Subtype.val_injective.injOn)
    exact fun n h => hmem _ h
  have hcard : (Fintype.card (Interval N):ℝ) = 2*(N:ℝ) := by
    rw [Fintype.card_coe]
    simp only [PrimeScale.interval,Nat.card_Icc,Nat.floor_natCast,Nat.add_sub_cancel]
    rw [Nat.cast_mul,Nat.cast_ofNat]
  rw [avg_flag,hcard]
  change (A.card:ℝ) / (2*(N:ℝ)) ≤ τ
  exact (div_le_iff₀ (by positivity : 0 < 2*(N:ℝ))).mpr ((Nat.cast_le.mpr hc).trans he)

def SameTest (N : ℕ) (E : Finset ℕ) (T V : ℕ → G) (ψ : G →* Circle) :=
  ∀ n : ℕ, 0 < n → n ≤ 2*N → n ∉ E → ψ (T n) = ψ (V n)

theorem test_change (hn : 0 < N) (he : (E.card:ℝ) ≤ τ*(2*N))
    (h : SameTest N E T V ψ) : ‖intLaw N T ψ - intLaw N V ψ‖ ≤ 2*τ := by
  have hh (n : Interval N) :
      ‖(ψ (T n.val):ℂ) - (ψ (V n.val):ℂ)‖ ≤ 2 * flag (n.val ∈ E) := by
    by_cases hu : n.val ∈ E
    · rw [flag,if_pos hu,mul_one]
      exact (norm_sub_le _ _).trans (by rw [Circle.norm_coe,Circle.norm_coe]; norm_num)
    have hx := n.property
    simp only [PrimeScale.interval,mem_Icc,Nat.floor_natCast] at hx
    rw [h _ hx.1 hx.2 hu,sub_self,norm_zero,flag,if_neg hu,mul_zero]
  unfold intLaw coefficient
  rw [← Sieve.mean_sub]
  refine (norm_mean _).trans ((avg_mono hh).trans ?_)
  rw [avg_mul]
  exact mul_le_mul_of_nonneg_left (interval_exception hn he) (by norm_num)

theorem product_change (hn : 0 < N) (he : (E.card:ℝ) ≤ τ*(2*N))
    (χ : Eight → G →* Circle) (h : ∀ i, SameTest N E T V (χ i)) :
    ‖(∏ i, intLaw N T (χ i)) - ∏ i, intLaw N V (χ i)‖ ≤
      Fintype.card Eight * (2*τ) := by
  have : Nonempty (Interval N) := interval_has hn
  refine (prod_delta _ (fun i => show ‖intLaw N T (χ i)‖ ≤ 1 from mean_bound_one _)
    (fun i => show ‖intLaw N V (χ i)‖ ≤ 1 from mean_bound_one _)).trans ?_
  refine (sum_le_sum (s := univ) (fun i _ => test_change hn he (h i))).trans_eq ?_
  rw [sum_const,card_univ,nsmul_eq_mul]

end Pythagorean.Profiles

