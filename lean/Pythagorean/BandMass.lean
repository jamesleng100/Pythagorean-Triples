import Pythagorean.BandDetection
import Pythagorean.PrincipalCuts

/-!
# The second moment at a light value
-/

noncomputable section

namespace Pythagorean.Bands

open Finset Spectrum Gaussian PrimeScale
open scoped Classical

variable {N d : ℕ} {U : D → ℝ} {S : Finset ℝ} {R r a η : ℝ}

abbrev segment (N : ℕ) := Icc 1 (2*N)

def bucket (U : D → ℝ) (S : Finset ℝ) (R : ℝ) (N : ℕ) (a : ℝ) :=
  (segment N).filter fun n => Within S (4*R) (a - U (posNat n))

def Heavy (U : D → ℝ) (S : Finset ℝ) (R : ℝ) (N : ℕ) (η a : ℝ) :=
  η * (↑(2*N:ℕ):ℝ) ≤ (bucket U S R N a).card

theorem Within.mono (h : Within S r a) (hle : r ≤ R) : Within S R a := by
  obtain ⟨s,hs,h⟩ := h
  exact ⟨s,hs,h.trans hle⟩

theorem heavy_mono (h : Heavy U S r N η a) (hle : r ≤ R) : Heavy U S R N η a := by
  have hb : bucket U S r N a ⊆ bucket U S R N a := fun n hn =>
    mem_filter.mpr ⟨(mem_filter.mp hn).1,Within.mono (mem_filter.mp hn).2 (by linarith)⟩
  exact le_trans h (Nat.cast_le.mpr (card_le_card hb))

theorem interval_size (N : ℕ) : (segment N).card = 2*N := by
  rw [segment,Nat.card_Icc,Nat.add_sub_cancel]

theorem excess_bound (hη : 0 ≤ η)
    {A : Finset D} (hs : ∀ n m : D, 0 < coefficient A (n/m) →
      Within S (4*R) (U n-U m))
    {t : Fin d → Finset ℕ} (ht : ∀ i, t i ⊆ segment N)
    (hl : ∀ i, ∀ n ∈ t i, ¬ Heavy U S R N η (U (posNat n))) :
    excess A t posNat ≤ d * (η*(↑(2*N:ℕ):ℝ)^2) := by
  let M := (↑(2*N:ℕ):ℝ)
  have hm : 0 ≤ M := Nat.cast_nonneg _
  have hu (i : Fin d) (n) (hn : n ∈ t i) :
      (∑ m ∈ t i, coefficient A (posNat n / posNat m)) ≤ η*M := by
    let P := fun m => Within S (4*R) (U (posNat n)-U (posNat m))
    let b := (t i).filter P
    have hb : b ⊆ bucket U S R N (U (posNat n)) :=
      fun m h => mem_filter.mpr ⟨ht i (mem_filter.mp h).1,(mem_filter.mp h).2⟩
    refine le_trans (b := ∑ m ∈ b, (1:ℝ)) ?_ ?_
    · unfold b
      rw [sum_filter]
      refine sum_le_sum fun m _ => ?_
      split
      · exact (coefficient_bounds _ _).2
      rename_i h
      exact le_of_not_gt fun h' => h (hs _ _ h')
    rw [sum_const,nsmul_eq_mul,mul_one]
    exact (Nat.cast_le.mpr (card_le_card hb)).trans (not_le.mp (hl i n hn)).le
  unfold excess
  refine (sum_le_sum (s := univ) (g := fun _ => η*M^2) fun i _ => ?_).trans_eq
    (by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul])
  refine (sum_le_sum (fun n hn => hu i n hn)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  have hsize : ((t i).card:ℝ) ≤ M :=
    Nat.cast_le.mpr ((card_le_card (ht i)).trans_eq (interval_size N))
  exact (mul_le_mul_of_nonneg_right hsize (mul_nonneg hη hm)).trans_eq (by ring)

end Pythagorean.Bands

