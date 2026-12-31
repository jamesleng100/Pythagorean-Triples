import Pythagorean.PrincipalCoset
import Pythagorean.PrincipalDetection

/-!
# A character test on the eight forms and the collision count on a slot

The interval subsets are allowed to depend on the forms, scale and
designated slot. They are common to all character tests.
-/

noncomputable section

namespace Pythagorean.Principal

open Gaussian PrimeScale Concentration Finset Filter
open scoped Classical

def sample (L : Eight → Lattice) (N : ℕ) := (box N).filter (Inside L N)

def Detects (L : Eight → Lattice) (N : ℕ) (i : Eight)
    {d : ℕ} (t : Fin d → Finset ℕ) (δ ρ : ℝ) :=
  ∀ χ : (Eight → D) →* Circle,
    δ * scale N ≤ ‖∑ z ∈ sample L N, (χ (inputs L z) : ℂ)‖ →
    ∃ r, ρ * (↑(2*N : ℕ) : ℝ) ≤ ‖∑ n ∈ t r, (χ (singleSlot i (posNat n)) : ℂ)‖

def LineDetection : Prop :=
  ∀ L : Eight → Lattice, Separate L → ∀ δ : ℝ, 0 < δ →
    ∃ (d : ℕ) (ρ : ℝ), 0 < ρ ∧ ∀ᶠ N : ℕ in atTop, ∀ i : Eight,
      ∃ t : Fin d → Finset ℕ, (∀ r, t r ⊆ interval (↑(2*N:ℕ))) ∧ Detects L N i t δ ρ

theorem region_card (L : Eight → Lattice) (N : ℕ) :
    ((sample L N).card : ℝ) ≤ 4 * scale N := by
  refine (Nat.cast_le.mpr (card_filter_le _ _)).trans ?_
  rw [box_card,scale]
  push_cast
  nlinarith [Nat.cast_nonneg (α := ℝ) N]

theorem region_count (L : Eight → Lattice) (N : ℕ) (C : Set (Eight → D)) :
    portion L N C * scale N = ∑ z ∈ sample L N, flag (inputs L z ∈ C) := by
  rw [portion,div_mul_cancel₀ _ (scale_pos _).ne',sample,sum_filter]
  apply sum_congr rfl
  intro z _
  by_cases h : Inside L N z <;> simp [flag,h]

variable {G : Type} [CommGroup G] {H : Subgroup D} {d N : ℕ} {α : ℝ}

omit [CommGroup G] in
theorem collision_bound (hN : 0 < N) (hα : 0 ≤ α) (g : ℕ → G)
    (hg : ∀ n m, g n = g m → Same H (posNat m) (posNat n))
    {t : Fin d → Finset ℕ} (ht : ∀ r, t r ⊆ interval (↑(2*N:ℕ)))
    (hw : ∀ q, weight N H q < α) :
    collisions t g ≤ d * (α * (↑(2*N:ℕ) : ℝ)^2) := by
  let m := (↑(2*N:ℕ) : ℝ)
  have hm : 0 < m := by unfold m; positivity
  have hb (r : Fin d) (n : ℕ) : ∑ y ∈ t r, flag (g n = g y) ≤ α * m := by
    have hx : (∑ y ∈ interval m, flag (Same H (posNat y) (posNat n))) < α * m :=
      (div_lt_iff₀ hm).mp (hw (posNat n))
    refine le_trans ?_ hx.le
    refine le_trans (sum_le_sum (s := t r) (g := fun y => flag (Same H (posNat y) (posNat n))) ?_)
      (sum_le_sum_of_subset_of_nonneg (ht r) fun _ _ _ => (flag_bounds _).1)
    intro y _
    by_cases h : g n = g y
    · simp [flag,h,hg _ _ h]
    rw [flag,if_neg h]
    exact (flag_bounds _).1
  have hc (r : Fin d) : ((t r).card : ℝ) ≤ m := by
    refine (Nat.cast_le.mpr (card_le_card (ht r))).trans_eq ?_
    simp only [m,interval,Nat.card_Icc,Nat.floor_natCast,Nat.add_sub_cancel]
  refine (sum_le_sum (s := univ) (g := fun _ : Fin d => α * m^2) ?_).trans_eq ?_
  · intro r _
    refine (sum_le_sum (fun n _ => hb r n)).trans ?_
    rw [sum_const,nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right (hc r) (by positivity : 0 ≤ α * m)).trans_eq (by ring)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

end Pythagorean.Principal

