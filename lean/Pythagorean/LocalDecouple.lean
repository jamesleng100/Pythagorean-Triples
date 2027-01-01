import Pythagorean.LocalProducts
import Pythagorean.CubeAverage

/-!
# Replacing factors using pairwise first moments

Only pairwise independence is needed for the fluctuations. The coordinates
need not be jointly independent.
-/

noncomputable section

namespace Pythagorean.Residues

open Sieve Concentration Finset Pythagorean.Cube
open scoped Classical

variable {I X : Type} [Fintype X] [Nonempty X] {B : ℝ} {f : I → X → ℂ} {μ : I → ℂ}

def jointOn (f : I → X → ℂ) (s : Finset I) (x : X) := ∏ j ∈ s, f j x

theorem one_step (hf : ∀ i x, ‖f i x‖ ≤ 1) (hm : ∀ i, cmean (f i) = μ i)
    (hb : ∀ i j, i ≠ j → avg (fun x => ‖f i x - μ i‖ * ‖f j x - 1‖) ≤ B)
    {i : I} {s : Finset I} (hi : i ∉ s) :
    ‖cmean (jointOn f (insert i s)) - μ i * cmean (jointOn f s)‖ ≤ s.card * B := by
  have he : cmean (jointOn f (insert i s)) - μ i * cmean (jointOn f s) =
      cmean (fun x => (f i x - μ i) * (jointOn f s x - 1)) := by
    have h₁ : cmean (fun x => f i x - μ i) = 0 := by
      rw [mean_sub,mean_const,hm,sub_self]
    rw [← Sieve.mean_mul,← mean_sub]
    have hx : (fun x => (f i x - μ i) * (jointOn f s x - 1)) =
        fun x => (jointOn f (insert i s) x - μ i * jointOn f s x) - (f i x - μ i) := by
      funext x
      simp only [jointOn,prod_insert hi]
      ring
    rw [hx,mean_sub (g := fun x => f i x - μ i),h₁,sub_zero]
  rw [he]
  refine (norm_mean _).trans ?_
  let g := fun j x => ‖f i x - μ i‖ * ‖f j x - 1‖
  refine le_trans (b := avg (fun x => ∑ j ∈ s, g j x)) (avg_mono fun x => ?_) ?_
  · rw [norm_mul]
    unfold g
    rw [← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    simpa only [prod_const_one,jointOn] using
      prod_delta s (fun j => hf j x) (g := fun _ => 1) (fun _ => (norm_one (α := ℂ)).le)
  rw [avg_sum]
  refine (sum_le_sum (s := s) (g := fun _ => B) (fun j hj => hb i j
    (fun h => hi (h.symm ▸ hj)))).trans_eq ?_
  rw [sum_const,nsmul_eq_mul]

theorem decouple [Fintype I] (hB : 0 ≤ B) (hf : ∀ i x, ‖f i x‖ ≤ 1)
    (hm : ∀ i, cmean (f i) = μ i)
    (hb : ∀ i j, i ≠ j → avg (fun x => ‖f i x - μ i‖ * ‖f j x - 1‖) ≤ B)
    (s : Finset I) :
    ‖cmean (jointOn f s) - ∏ j ∈ s, μ j‖ ≤ s.card * (Fintype.card I * B) := by
  induction s using Finset.induction_on with
  | empty => simp only [jointOn,prod_empty,mean_const,sub_self,norm_zero,card_empty,
      Nat.cast_zero,zero_mul,le_refl]
  | @insert i s hi ih =>
    have hu : ‖μ i‖ ≤ 1 := (hm i) ▸ mean_bound (hf i)
    rw [prod_insert hi,card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,add_mul,
      one_mul,add_comm]
    have htri (a b c : ℂ) : ‖a-c‖ ≤ ‖a-b‖ + ‖b-c‖ := by
      simpa only [dist_eq_norm] using dist_triangle a b c
    refine (htri _ (μ i * cmean (jointOn f s)) _).trans
      (add_le_add ((one_step hf hm hb hi).trans ?_) ?_)
    · exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_univ s)) hB
    rw [← mul_sub,norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hu).trans ih

end Pythagorean.Residues

