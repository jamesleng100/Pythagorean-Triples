import Pythagorean.ConstantMass

/-!
# The group of shifts preserving a large atom threshold
-/

noncomputable section

namespace Pythagorean.PrimeScale.Data

open Set Concentration Filter

variable {ι G : Type} [CommGroup G] (d : Data ι G)

theorem threshold {b : ℝ} (hb : 0 < b) :
    ∃ c : ℝ, 0 < c ∧ c < b ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ v, δ ≤ |d.atom 0 v - c| := by
  obtain ⟨B,hB,h⟩ := d.finite_above 0 (show 0 < b/4 by positivity)
  obtain ⟨c,hc,hc'⟩ : ∃ c ∈ Icc (b/2) (3*b/4), c ∉ B := by
    by_contra! hn
    exact (Set.Icc_infinite (show b/2 < 3*b/4 by linarith)) (hB.subset (fun _ => hn _))
  obtain ⟨δ,hδ,he⟩ := Metric.isOpen_iff.mp hB.isClosed.isOpen_compl c hc'
  obtain ⟨hl,hu⟩ := hc
  refine ⟨c,by linarith,by linarith,min δ (b/4),by positivity,?_⟩
  intro v
  by_cases hv : b/4 ≤ d.atom 0 v
  · refine (min_le_left _ _).trans (le_of_not_gt fun hh => ?_)
    rw [← Real.dist_eq] at hh
    exact he hh (h v hv)
  exact (min_le_right _ _).trans (by linarith [neg_le_abs (d.atom 0 v - c)])

def shifts (c : ℝ) : Subgroup (ι → G) where
  carrier := {g | ∀ v, c ≤ d.atom 0 (g*v) ↔ c ≤ d.atom 0 v}
  one_mem' := fun v => by rw [one_mul]
  mul_mem' := by
    intro g h hg hh v
    rw [mul_assoc]
    exact (hg _).trans (hh _)
  inv_mem' := by
    intro g hg v
    have hh := (hg (g⁻¹*v)).symm
    rwa [mul_inv_cancel_left] at hh

theorem sparse_shifts {c δ : ℝ} (hδ : 0 < δ) (hs : ∀ v, δ ≤ |d.atom 0 v - c|) :
    Sparse {p | d.value p ∉ d.shifts c} := by
  refine (d.sparse_deviation 0 hδ).mono ?_
  intro p hp
  by_contra hn
  apply hp
  intro v
  have h : |d.deviation 0 p (d.value p * v)| < δ :=
    lt_of_not_ge fun h => hn ⟨_,h⟩
  rw [deviation,mul_div_cancel_left,d.constant_mass (0-Real.log p) 0] at h
  obtain ⟨h₁,h₂⟩ := abs_lt.mp h
  have hh := hs v
  rcases le_total c (d.atom 0 v) with hu|hu
  · rw [abs_of_nonneg (sub_nonneg.mpr hu)] at hh
    exact iff_of_true (by linarith) hu
  rw [abs_of_nonpos (sub_nonpos.mpr hu)] at hh
  exact iff_of_false (by linarith) (by linarith)

theorem shift_cover {c : ℝ} (hc : 0 < c) {v : ι → G} (hv : c ≤ d.atom 0 v) :
    ∃ s : Finset (ι → G), ∀ g ∈ d.shifts c, ∃ w ∈ s, g =ᶠ[(d.P : Filter ι)] w := by
  classical
  obtain ⟨s,hs⟩ := d.cover_masses 0 hc
  refine ⟨s.image (· / v),?_⟩
  intro g hg
  obtain ⟨w,hw,he⟩ := hs (g*v) ((hg v).mpr hv)
  refine ⟨w/v,Finset.mem_image_of_mem _ hw,?_⟩
  filter_upwards [he] with i hi
  rw [Pi.div_apply,← hi,Pi.mul_apply,mul_div_cancel_right]

end Pythagorean.PrimeScale.Data

