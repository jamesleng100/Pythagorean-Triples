import Pythagorean.AngleBound
import Pythagorean.Pretence

/-!
# A summable majorant for the prime tails

The small-prime variance and the square-divisibility estimate will
both use this majorant. Only finite subsets of a tail are summed.
-/

noncomputable section

namespace Pythagorean.Concentration

open Finset Filter Sieve
open scoped Topology

def angle (χ : D →* Circle) (p : ℕ) : ℝ := Complex.arg (χ (posNat p))

def cost (θ : ℕ → ℝ) (p : ℕ) := (θ p)^2 / (p:ℝ) + 1/(p:ℝ)^2

theorem cost_nonneg (θ : ℕ → ℝ) (p : ℕ) : 0 ≤ cost θ p := by unfold cost; positivity

theorem angle_summable {χ : D →* Circle} (h : SmallDiscrepancy χ) :
    Summable (fun p : Nat.Primes => cost (angle χ) p.val) := by
  have ha := (Real.summable_one_div_nat_pow.mpr (by decide : 1 < (2:ℕ))).comp_injective
    (show Function.Injective (fun p : Nat.Primes => p.val) from Subtype.val_injective)
  unfold SmallDiscrepancy at h
  refine Summable.of_nonneg_of_le (fun _ => cost_nonneg _ _) ?_
    ((h.mul_left ((Real.pi / 2)^2)).add ha)
  intro p
  unfold cost angle
  dsimp only [Function.comp_apply]
  rw [← mul_div_assoc]
  exact add_le_add_left (div_le_div_of_nonneg_right (angle_sq_bound _) (Nat.cast_nonneg _)) _

theorem cost_small {θ : ℕ → ℝ} (h : Summable (fun p : Nat.Primes => cost θ p.val))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ Y : ℕ, ∀ s : Finset ℕ, (∀ p ∈ s, Nat.Prime p ∧ Y < p) → (∑ p ∈ s, cost θ p) < ε := by
  have hs : Summable ({p : ℕ | Nat.Prime p}.indicator (cost θ)) :=
    summable_subtype_iff_indicator.mp h
  obtain ⟨t,ht⟩ := summable_iff_vanishing.mp hs (Set.Iio ε) (gt_mem_nhds hε)
  refine ⟨t.sup id,fun s hsp => ?_⟩
  have hd : Disjoint s t := Finset.disjoint_left.mpr fun p hp hp' =>
    (not_le.mpr (hsp p hp).2) (Finset.le_sup (f := id) hp')
  have he : (∑ p ∈ s, cost θ p) =
      ∑ p ∈ s, {q : ℕ | Nat.Prime q}.indicator (cost θ) p :=
    sum_congr rfl fun p hp => (Set.indicator_of_mem (show p ∈ {q : ℕ | Nat.Prime q} from
      (hsp p hp).1) _).symm
  rw [he]
  exact ht s hd

def band (a b : ℕ) := primes b \ primes a

theorem band_member {p a b : ℕ} : p ∈ band a b ↔ Nat.Prime p ∧ a < p ∧ p ≤ b := by
  rw [band,Finset.mem_sdiff]
  have h (n : ℕ) : p ∈ primes n ↔ Nat.Prime p ∧ p ≤ n := by
    rw [primes,Finset.mem_filter,Finset.mem_range,Nat.lt_succ_iff,and_comm]
  rw [h,h]
  constructor
  · rintro ⟨⟨hp,hb⟩,ha⟩
    exact ⟨hp,lt_of_not_ge fun he => ha ⟨hp,he⟩,hb⟩
  · rintro ⟨hp,ha,hb⟩
    exact ⟨⟨hp,hb⟩,fun hh => ha.not_ge hh.2⟩

theorem band_size (a b : ℕ) : (band a b).card ≤ b := by
  have hh : band a b ⊆ Finset.Icc 1 b := by
    intro p hp
    exact Finset.mem_Icc.mpr ⟨(band_member.mp hp).1.pos,(band_member.mp hp).2.2⟩
  have ht := card_le_card hh
  rw [Nat.card_Icc] at ht
  omega

end Pythagorean.Concentration
