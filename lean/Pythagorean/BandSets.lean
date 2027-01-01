import Pythagorean.BandGrowth

/-!
# A bounded enlargement of the densest interval slice
-/

noncomputable section

namespace Pythagorean.Bands

open Spectrum Finset
open scoped Classical

variable {U : D → ℝ} {A : Finset D} {B S : Finset ℝ} {R a : ℝ} {x q : D}

def Within (S : Finset ℝ) (R y : ℝ) := ∃ s ∈ S, |y-s| ≤ R

def region (U : D → ℝ) (A : Finset D) (S : Finset ℝ) (R a : ℝ) :=
  S.biUnion fun b => band U A (2*R) (a+b)

theorem double_size (U : D → ℝ) (A : Finset D) (R a : ℝ) :
    (band U A (2*R) a).card ≤ 2 * peak U A R := by
  have h : band U A (2*R) a ⊆ band U A R (a-R) ∪ band U A R (a+R) := by
    intro x hx
    obtain ⟨ha,hu⟩ := mem_filter.mp hx
    obtain ⟨h₁,h₂⟩ := abs_le.mp hu
    rcases le_total (U x) a with he|he
    · exact mem_union_left _ (mem_filter.mpr ⟨ha,abs_le.mpr ⟨by linarith,by linarith⟩⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨ha,abs_le.mpr ⟨by linarith,by linarith⟩⟩)
  rw [two_mul (peak U A R)]
  exact (card_le_card h).trans ((card_union_le _ _).trans
    (Nat.add_le_add (peak_dominates _ _ _ _) (peak_dominates _ _ _ _)))

theorem region_mem :
    x ∈ region U A S R a ↔ x ∈ A ∧ Within S (2*R) (U x - a) := by
  simp only [region,band,mem_biUnion,mem_filter,Within,sub_add_eq_sub_sub]
  aesop

theorem region_size (U : D → ℝ) (A : Finset D) (S : Finset ℝ) (R a : ℝ) :
    (region U A S R a).card ≤ S.card * (2 * peak U A R) := by
  refine card_biUnion_le.trans ?_
  refine (sum_le_sum (s := S) (fun b _ => double_size U A R (a+b))).trans_eq ?_
  rw [sum_const,smul_eq_mul]

def enlarge (S B : Finset ℝ) := insert 0 ((S ×ˢ B).image (fun b => b.1+b.2))

theorem extend_step (hb : ∀ q r, U (q*r) - U q - U r ∈ B)
    (hu : Within S R (U q)) (hx : |U x - a| ≤ R) :
    Within (enlarge S B) (2*R) (U (q*x)-a) := by
  obtain ⟨s,hs,h⟩ := hu
  let b := U (q*x) - U q - U x
  refine ⟨s+b,mem_insert_of_mem (mem_image.mpr
    ⟨(s,b),mem_product.mpr ⟨hs,hb q x⟩,rfl⟩),?_⟩
  rw [show U (q*x) - a - (s+b) = (U q-s)+(U x-a) by unfold b; ring,two_mul]
  exact (abs_add_le _ _).trans (add_le_add h hx)

theorem inside_size {T : Finset D} (hr : 0 ≤ R) (hA : A ⊆ T)
    (ha : ∀ x ∈ A, q*x ∈ T) (hb : ∀ q r, U (q*r) - U q - U r ∈ B)
    (hu : Within S R (U q)) :
    (band U A R a).card ≤ (inside (region U T (enlarge S B) R a) q).card := by
  refine card_le_card fun x hx => ?_
  obtain ⟨h₁,h₂⟩ := mem_filter.mp hx
  refine mem_filter.mpr ⟨region_mem.mpr ⟨hA h₁,0,mem_insert_self _ _,?_⟩,
    region_mem.mpr ⟨ha x h₁,extend_step hb hu h₂⟩⟩
  rw [sub_zero]
  exact h₂.trans (by linarith)

end Pythagorean.Bands

