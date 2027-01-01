import Pythagorean.BandSets

/-!
# Support of the overlap coefficient

All possible centres are independent of the radius and of the location
of the chosen slice.
-/

noncomputable section

namespace Pythagorean.Bands

open Spectrum Finset
open scoped Classical

variable {U : D → ℝ} {A : Finset D} {B S : Finset ℝ} {R a : ℝ} {x q n m : D}

def gaps (S B : Finset ℝ) :=
  ((S ×ˢ S) ×ˢ (B ×ˢ B)).image fun t => t.1.1 - t.1.2 + t.2.1 - t.2.2

theorem enlarge_size (S B : Finset ℝ) :
    (enlarge S B).card ≤ S.card * B.card + 1 := by
  refine (card_insert_le _ _).trans (Nat.add_le_add_right ?_ _)
  exact card_image_le.trans_eq (card_product _ _)

theorem gaps_size (S B : Finset ℝ) :
    (gaps S B).card ≤ (S.card*S.card)*(B.card*B.card) := by
  exact card_image_le.trans_eq (by simp only [card_product])

theorem difference (hb : ∀ q r, U (q*r) - U q - U r ∈ B)
    (hx : Within S (2*R) (U x-a)) (hy : Within S (2*R) (U (n/m*x)-a)) :
    Within (gaps S B) (4*R) (U n - U m) := by
  obtain ⟨s,hs,hu⟩ := hx
  obtain ⟨t,ht,hv⟩ := hy
  let q := n/m
  let f := fun r => U (q*r) - U q - U r
  refine ⟨t-s+f m-f x,mem_image.mpr ⟨((t,s),(f m,f x)),
    mem_product.mpr ⟨mem_product.mpr ⟨ht,hs⟩,mem_product.mpr ⟨hb _ _,hb _ _⟩⟩,rfl⟩,?_⟩
  have he : U n - U m - (t-s+f m-f x) = (U (n/m*x)-a-t) - (U x-a-s) := by
    unfold f q
    rw [div_mul_cancel]
    ring
  rw [he,show 4*R = 2*R+2*R by ring]
  exact (abs_sub _ _).trans (add_le_add hv hu)

theorem coefficient_bounds (A : Finset D) (q : D) :
    0 ≤ coefficient A q ∧ coefficient A q ≤ 1 := by
  refine ⟨by unfold coefficient; positivity,?_⟩
  exact div_le_one_of_le₀ (Nat.cast_le.mpr (card_filter_le _ _)) (Nat.cast_nonneg _)

theorem supported (hb : ∀ q r, U (q*r) - U q - U r ∈ B)
    (hp : 0 < coefficient (region U A S R a) (n/m)) :
    Within (gaps S B) (4*R) (U n - U m) := by
  have hx : (inside (region U A S R a) (n/m)).Nonempty := by
    by_contra h
    rw [coefficient,not_nonempty_iff_eq_empty.mp h,card_empty,Nat.cast_zero,zero_div] at hp
    exact (lt_irrefl _ hp)
  obtain ⟨x,hx⟩ := hx
  obtain ⟨hx,hy⟩ := mem_filter.mp hx
  exact difference hb (region_mem.mp hx).2 (region_mem.mp hy).2

end Pythagorean.Bands

