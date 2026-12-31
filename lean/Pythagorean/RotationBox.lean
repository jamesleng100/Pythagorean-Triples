import Pythagorean.GaussianResidue

/-!
# Reindexing a square sum by one rotation
-/

noncomputable section

namespace Pythagorean.Gaussian

open Concentration Finset
open scoped Classical

variable {p N : ℕ}

def box (N : ℕ) : Finset Lattice :=
  Icc (-(N:ℤ)) N ×ˢ Icc (-(N:ℤ)) N

theorem box_card (N : ℕ) : (box N).card = (2*N+1)^2 := by
  simp only [box,card_product,Int.card_Icc,sq]
  congr 1 <;> omega

theorem point_inj : Function.Injective (@point N) := by
  intro x y he
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
  exact Prod.ext (Fin.ext (Int.ofNat_injective h₁)) (Fin.ext (Int.ofNat_injective h₂))

theorem preimage_bound (t : Turn p) {x : Grid.Square N} {z : Lattice}
    (he : t.apply z = point x) : z ∈ box N := by
  have hx : (x.1.val:ℤ) ≤ N := by exact_mod_cast Nat.le_of_lt_succ x.1.isLt
  have hy : (x.2.val:ℤ) ≤ N := by exact_mod_cast Nat.le_of_lt_succ x.2.isLt
  have hh : normSq (point x) ≤ 2 * (N:ℤ)^2 := by
    have h₁ := pow_le_pow_left₀ (by positivity) hx 2
    have h₂ := pow_le_pow_left₀ (by positivity) hy 2
    simp only [normSq,point]
    linarith
  rw [← he,t.norm_apply] at hh
  have hp : (2:ℤ) ≤ p := by exact_mod_cast t.large.le
  have hl : normSq z ≤ (N:ℤ)^2 := by
    have := mul_le_mul_of_nonneg_right hp (show 0 ≤ normSq z by unfold normSq; positivity)
    linarith
  unfold normSq at hl
  have hb (a : ℤ) (ha : a^2 ≤ (N:ℤ)^2) : -(N:ℤ) ≤ a ∧ a ≤ N := by
    have := sq_le_sq.mp ha
    rw [abs_of_nonneg (Int.natCast_nonneg N)] at this
    exact abs_le.mp this
  exact mem_product.mpr ⟨mem_Icc.mpr (hb _ (by linarith [sq_nonneg z.2])),
    mem_Icc.mpr (hb _ (by linarith [sq_nonneg z.1]))⟩

def Supported (N : ℕ) (F : Lattice → ℂ) :=
  ∀ z, F z ≠ 0 → ∃ x : Grid.Square N, point x = z

theorem turn_sum (t : Turn p) {F : Lattice → ℂ} (hs : Supported N F) :
    (∑ x : Grid.Square N, ((t.dividesAt x:ℝ):ℂ) * F (point x)) =
      ∑ z ∈ box N, F (t.apply z) := by
  let f := fun z (x : Grid.Square N) => if t.apply z = point x then F (point x) else 0
  have h₁ (x : Grid.Square N) :
      ((t.dividesAt x:ℝ):ℂ) * F (point x) = ∑ z ∈ box N, f z x := by
    by_cases he : ∃ w, t.apply w = point x
    · obtain ⟨w,hw⟩ := he
      rw [sum_eq_single_of_mem w (preimage_bound t hw)]
      · simp [Turn.dividesAt,flag,f,show ∃ w, t.apply w = point x from ⟨w,hw⟩,hw]
      · intro z _ hne
        exact if_neg fun h => hne (t.injective (h.trans hw.symm))
    · push Not at he
      simp [Turn.dividesAt,flag,f,he,not_exists.mpr he]
  have h₂ (z : Lattice) : (∑ x, f z x) = F (t.apply z) := by
    by_cases he : ∃ x : Grid.Square N, point x = t.apply z
    · obtain ⟨x,hx⟩ := he
      rw [sum_eq_single x]
      · simp [f,hx]
      · intro y _ hne
        exact if_neg fun h => hne (point_inj (h.symm.trans hx.symm))
      · simp
    have hz : F (t.apply z) = 0 := not_not.mp (mt (hs _) he)
    have ht (x : Grid.Square N) : t.apply z ≠ point x := fun h => he ⟨x,h.symm⟩
    simp [f,ht,hz]
  simp only [h₁]
  rw [sum_comm]
  exact sum_congr rfl fun z _ => h₂ z

end Pythagorean.Gaussian

