import Pythagorean.BandPin
import Pythagorean.BandContrast

/-!
# A positive fraction with three of the four entries controlled
-/

noncomputable section

namespace Pythagorean.Bands

open Gaussian Principal Finset
open scoped Classical

variable {N k : ℕ} {L : Eight → Lattice} {E : Finset Lattice} {i : Eight}
    {U : D → ℝ} {B : Finset ℝ} {C : Four → ℝ} {r η δ κ τ : ℝ}

theorem near_rows {z w : Lattice} (hr : r < sizeAt L U C w)
    (hd : ∀ j ∈ univ.erase i, |U (inputs L z j) - U (inputs L w j)| ≤ 8*r)
    (j : Four) (hj : j ≠ i.1) :
    |entry U C (inputs L z) j - entry U C (inputs L w) j| ≤ 16 * sizeAt L U C w := by
  have hh (b : Bool) : (j,b) ∈ univ.erase i :=
    mem_erase.mpr ⟨fun h => hj (congrArg Prod.fst h),mem_univ _⟩
  obtain ⟨h₁,h₂⟩ := abs_le.mp (hd _ (hh false))
  obtain ⟨h₃,h₄⟩ := abs_le.mp (hd _ (hh true))
  unfold entry
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem gather (hn : 0 < N) (hη : 0 < η) (hB : B.card ≤ k)
    (hL : Separate L) (hE : E ⊆ sample L N)
    (hδ : 0 < δ) (hbig : δ * scale N ≤ E.card)
    (hk : 0 < κ) (hk' : 64*κ^2 ≤ τ/4) (hk'' : 64*τ ≤ δ*κ)
    (hτ : 0 < τ) (hτ' : τ ≤ δ/2)
    (hp : ∀ z ∈ E, 0 < sizeAt L U C z)
    (ha : ∀ b, 0 < b → hits E (fun z => sizeAt L U C z = b) ≤ τ * scale N)
    (hl : RarelyLight L N (radiusStatus U C B N η) (sizeAt L U C) (τ/32)) :
    ∃ (i : Eight) (F : Finset Lattice), F ⊆ E ∧
      (portion (cap k) η ^ 7 * (τ/16)) * scale N ≤ F.card ∧
      ∀ z ∈ F, ∀ w ∈ F, ∀ j : Four, j ≠ i.1 →
        |entry U C (inputs L z) j - entry U C (inputs L w) j| ≤ 16 * sizeAt L U C w := by
  obtain ⟨r,i,S,_,hs,hsize,hh⟩ := find_seven hL (radius_nested _ _ _ _ _) hE
    hδ hbig hk hk' hk'' hτ hτ' hp ha hl
  obtain ⟨F,hF,hsize',hf⟩ := pin_many hn hη hB (univ.erase i) S
    (C := C) (L := L) (U := U) (r := r)
    (fun z hz j hj => (hh z hz).2 j (mem_erase.mp hj).1)
  refine ⟨i,F,hF.trans hs,?_,fun z hz w hw => near_rows (hh w (hF hw)).1 (hf z hz w hw)⟩
  rw [card_erase_of_mem (mem_univ i),card_univ,size_eight] at hsize'
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left hsize (pow_nonneg (portion_pos _ hη).le 7)).trans hsize'

theorem positive_portion (hδ : 0 < δ) :
    ∃ κ τ : ℝ, 0 < κ ∧ 64*κ^2 ≤ τ/4 ∧ 64*τ ≤ δ*κ ∧ 0 < τ ∧ τ ≤ δ/2 := by
  let κ := min 1 (δ/16384)
  have hk : 0 < κ := by unfold κ; positivity
  have h₁ : κ ≤ 1 := min_le_left _ _
  have h₂ : κ ≤ δ/16384 := min_le_right _ _
  refine ⟨κ,δ*κ/64,hk,?_,by linarith,by positivity,?_⟩
  · linarith only [mul_le_mul_of_nonneg_left h₂ hk.le]
  linarith only [hδ,mul_le_mul_of_nonneg_left h₁ hδ.le]

end Pythagorean.Bands

