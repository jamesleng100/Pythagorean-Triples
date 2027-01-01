import Pythagorean.BandMass
import Pythagorean.PairedError

/-!
# Reading one comparison of the four entries as a narrow band
-/

noncomputable section

namespace Pythagorean.Bands

open Gaussian Principal Infinitesimal Finset
open scoped Classical

def entry (U : D → ℝ) (C : Four → ℝ) (x : Eight → D) (j : Four) :=
  C j + U (x (j,false)) + U (x (j,true))

def width (v : Four → ℝ) :=
  rowSize (v (false,false)) (v (false,true)) (v (true,false)) (v (true,true))

def mate (j : Four) : Four := (j.1,!j.2)

theorem compare_width (v : Four → ℝ) (j : Four) : |v j - v (mate j)| ≤ width v := by
  have h₁ := abs_nonneg (v (false,false) - v (false,true))
  have h₂ := abs_nonneg (v (true,false) - v (true,true))
  have h₃ := abs_nonneg (v (false,true) - v (true,true))
  rcases j with ⟨b,c⟩
  cases b <;> cases c <;> simp only [width,rowSize,mate,Bool.not_true,Bool.not_false] <;>
    first | linarith | rw [abs_sub_comm]; linarith

def rowRatio (j : Four) : (Eight → D) →* D where
  toFun x := (x (j,false)*x (j,true))/(x (mate j,false)*x (mate j,true))
  map_one' := by simp
  map_mul' x y := by simp only [Pi.mul_apply,div_eq_mul_inv,mul_inv_rev]; ac_rfl

theorem row_ratio_slot (i : Eight) (q : D) : rowRatio i.1 (singleSlot i q) = q := by
  rcases i with ⟨⟨b,c⟩,e⟩
  cases c <;> cases e <;> simp [rowRatio,singleSlot,mate]

def centres (C : Four → ℝ) (j : Four) (B : Finset ℝ) :=
  (B ×ˢ (B ×ˢ B)).image (fun t => C (mate j) - C j + t.1 - t.2.1 - t.2.2)

theorem centres_size (C : Four → ℝ) (j : Four) (B : Finset ℝ) :
    (centres C j B).card ≤ B.card * (B.card * B.card) :=
  card_image_le.trans_eq (by simp only [card_product])

theorem row_band {U : D → ℝ} {B : Finset ℝ} {R : ℝ} {C : Four → ℝ} {x : Eight → D}
    (hb : ∀ q r, U (q*r) - U q - U r ∈ B)
    (hw : width (entry U C x) ≤ R) (j : Four) :
    Within (centres C j B) R (U (rowRatio j x)) := by
  let a := x (j,false)
  let b := x (j,true)
  let c := x (mate j,false)
  let d := x (mate j,true)
  let f := fun q r => U (q*r) - U q - U r
  let q := rowRatio j x
  have he : q*(c*d) = a*b := div_mul_cancel _ _
  refine ⟨C (mate j) - C j + f a b - f c d - f q (c*d),
    mem_image.mpr ⟨(f a b,f c d,f q (c*d)),mem_product.mpr
      ⟨hb _ _,mem_product.mpr ⟨hb _ _,hb _ _⟩⟩,rfl⟩,?_⟩
  have hh : U (rowRatio j x) - (C (mate j) - C j + f a b - f c d - f q (c*d)) =
      entry U C x j - entry U C x (mate j) := by
    unfold f
    rw [he]
    unfold entry a b c d q
    ring
  rw [hh]
  exact (compare_width _ _).trans hw

def offsets (c c' : Bool → ℝ) (j : Four) := if j.1 then c' j.2 else c j.2

theorem rotated_entry {p q : ℕ} (t : Turn p) (u : Turn q) (U : D → ℝ) (c c' : Bool → ℝ)
    (z : Lattice) (j : Four) :
    entry U (offsets c c') (inputs (forms t u) z) j =
      if j.1 then u.linearValue U c' z j.2 else t.linearValue U c z j.2 := by
  rcases j with ⟨b,j⟩
  cases b <;> simp [entry,offsets,inputs,forms,Turn.linearValue,Turn.input,Turn.linear]

end Pythagorean.Bands

