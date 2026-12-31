import Pythagorean.CubeSlot

/-!
# One common multiplicity and threshold for all eight slots
-/

noncomputable section

namespace Pythagorean.Cube

open Gaussian Principal Finset Filter Concentration
open scoped Classical

theorem Structure.line_detection (h : Structure) : LineDetection := by
  intro L hL δ hd
  choose d α ha hh using h.slot_detect hL hd
  obtain ⟨j,_,hj⟩ := exists_max_image univ d univ_nonempty
  obtain ⟨k,_,hk⟩ := exists_min_image univ α univ_nonempty
  refine ⟨d j,α k,ha k,?_⟩
  filter_upwards [eventually_all.mpr hh] with N hn
  intro i
  obtain ⟨t,ht,hχ⟩ := hn i
  let t' (r : Fin (d j)) := if hr : r.val < d i then t ⟨r.val,hr⟩ else ∅
  refine ⟨t',?_,?_⟩
  · intro r
    unfold t'
    split
    · exact ht _
    exact empty_subset _
  intro χ hc
  obtain ⟨r,hr⟩ := hχ χ hc
  refine ⟨⟨r.val,r.isLt.trans_le (hj _ (mem_univ i))⟩,?_⟩
  have he : t' ⟨r.val,r.isLt.trans_le (hj _ (mem_univ i))⟩ = t r := by
    simp [t',r.isLt]
  rw [he]
  exact (mul_le_mul_of_nonneg_right (hk i (mem_univ i)) (by positivity)).trans hr

end Pythagorean.Cube

