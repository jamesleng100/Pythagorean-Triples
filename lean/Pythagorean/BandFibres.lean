import Pythagorean.BandMass
import Pythagorean.LocalFibre

/-!
# A second moment with one light coordinate on a lattice box
-/

noncomputable section

namespace Pythagorean.Bands

open Finset Spectrum Gaussian Residues
open scoped Classical

variable {N d : ℕ} {U : D → ℝ} {S : Finset ℝ} {R η : ℝ}
    {A : Finset D} {a : Lattice}

def Light (a : Lattice) (U : D → ℝ) (S : Finset ℝ) (R : ℝ) (N : ℕ) (η : ℝ) (z : Lattice) :=
  (0 < dot a z ∧ dot a z ≤ 2*(N:ℤ)) ∧ ¬ Heavy U S R N η (U (positive (dot a z)))

theorem light_sum (ha : a ≠ 0)
    (hs : ∀ n m : D, 0 < coefficient A (n/m) → Within S (4*R) (U n-U m))
    {t : Finset Lattice} (ht : t ⊆ Gaussian.box N)
    (hl : ∀ z ∈ t, Light a U S R N η z)
    {z : Lattice} (hz : z ∈ t) :
    (∑ w ∈ t, coefficient A (positive (dot a z) / positive (dot a w))) ≤
      η*(↑(2*N:ℕ):ℝ)*(↑(2*N+1:ℕ):ℝ) := by
  let b := bucket U S R N (U (positive (dot a z)))
  let B := b.image (fun n : ℕ => (n:ℤ))
  let P := fun w => dot a w ∈ B
  have hb : t.filter P ⊆ fibres N a B :=
    fun w h => mem_filter.mpr ⟨ht (mem_filter.mp h).1,(mem_filter.mp h).2⟩
  have hB : B.card ≤ b.card := by unfold B; exact card_image_le
  have hc : (t.filter P).card ≤ b.card * (2*N+1) :=
    (card_le_card hb).trans ((fibre_bound ha N B).trans (Nat.mul_le_mul_right _ hB))
  refine le_trans (b := ∑ w ∈ t.filter P, (1:ℝ)) ?_ ?_
  · rw [sum_filter]
    refine sum_le_sum fun w hw => ?_
    split
    · exact (coefficient_bounds _ _).2
    rename_i h
    refine le_of_not_gt fun hp => h ?_
    obtain ⟨⟨h₁,h₂⟩,_⟩ := hl w hw
    have hw' : (dot a w).toNat ∈ b := mem_filter.mpr
      ⟨mem_Icc.mpr ⟨by omega,by omega⟩,hs _ _ hp⟩
    exact mem_image.mpr ⟨(dot a w).toNat,hw',Int.toNat_of_nonneg h₁.le⟩
  rw [sum_const,nsmul_eq_mul,mul_one]
  have hsize : (b.card:ℝ) ≤ η*(↑(2*N:ℕ):ℝ) := (not_le.mp (hl z hz).2).le
  refine (Nat.cast_le.mpr hc).trans ?_
  rw [Nat.cast_mul]
  exact mul_le_mul_of_nonneg_right hsize (Nat.cast_nonneg _)

theorem lattice_excess (ha : a ≠ 0) (hη : 0 ≤ η)
    (hs : ∀ n m : D, 0 < coefficient A (n/m) → Within S (4*R) (U n-U m))
    {t : Fin d → Finset Lattice} (ht : ∀ i, t i ⊆ Gaussian.box N)
    (hl : ∀ i, ∀ z ∈ t i, Light a U S R N η z) :
    excess A t (fun z => positive (dot a z)) ≤ d * (16 * η * scale N ^ 2) := by
  have hN : (↑(2*N:ℕ):ℝ)*(↑(2*N+1:ℕ):ℝ) ≤ 4 * scale N := by
    unfold scale
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) N]
  have hc (i) : ((t i).card:ℝ) ≤ 4*scale N := by
    refine (Nat.cast_le.mpr (card_le_card (ht i))).trans ?_
    rw [box_card,scale]
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) N]
  unfold excess
  refine (sum_le_sum (s := univ) (g := fun _ => 16 * η * scale N ^ 2) fun i _ => ?_).trans_eq
    (by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul])
  refine (sum_le_sum (fun _ hz => light_sum ha hs (ht i) (hl i) hz)).trans ?_
  rw [sum_const,nsmul_eq_mul,mul_assoc η]
  have hp := scale_pos N
  exact (mul_le_mul (hc i) (mul_le_mul_of_nonneg_left hN hη)
    (by positivity) (by positivity)).trans_eq (by ring)

end Pythagorean.Bands

