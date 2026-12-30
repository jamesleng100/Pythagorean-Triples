import Mathlib

/-!
# A positive cell with fixed conditional colour support

This is the first selection in the single-reference argument. No colour is
assumed to have a uniform lower bound everywhere.
-/

noncomputable section

namespace Pythagorean.Reference

open MeasureTheory Filter Set
open scoped ENNReal Topology

variable {X ι : Type*} [MeasurableSpace X] {μ : Measure X}

/-- Countable choices suffice even if the support sets are only specified
    up to null sets. -/
theorem positive_piece [Countable ι] {A : Set X} (hA : 0 < μ A)
    (U : ι → Set X) (h : ∀ᵐ x ∂μ, x ∈ A → ∃ i, x ∈ U i) :
    ∃ i, 0 < μ (A ∩ U i) := by
  by_contra! hn
  have h0 : μ (⋃ i, A ∩ U i) = 0 :=
    measure_iUnion_null fun i => nonpos_iff_eq_zero.mp (hn i)
  have hsub : A ≤ᵐ[μ] ⋃ i, A ∩ U i := by
    filter_upwards [h] with x hx hxA
    obtain ⟨i, hi⟩ := hx hxA
    exact mem_iUnion.mpr ⟨i, hxA, hi⟩
  exact hA.not_ge ((measure_mono_ae hsub).trans h0.le)

def palette (d : ι → X → ℝ) (I : Set ι) (δ : ℝ) : Set X :=
  {x | (∀ i ∈ I, δ ≤ d i x) ∧ ∀ i ∉ I, d i x = 0}

theorem measurable_palette [Finite ι] {d : ι → X → ℝ} (hd : ∀ i, Measurable (d i))
    (I : Set ι) (δ : ℝ) : MeasurableSet (palette d I δ) := by
  simp only [palette, ofPred_and, ofPred_forall]
  exact (MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
    measurableSet_le measurable_const (hd i)).inter
    (MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
      measurableSet_eq_fun (hd i) measurable_const)

omit [MeasurableSpace X] in
theorem palette_cover [Finite ι] {d : ι → X → ℝ} (x : X) (hd : ∀ i, 0 ≤ d i x) :
    ∃ p : Set ι × ℕ, x ∈ palette d p.1 (1 / (p.2 + 1 : ℝ)) := by
  let I := {i | 0 < d i x}
  have h : ∀ᶠ n : ℕ in atTop, ∀ i : I, 1 / (n + 1 : ℝ) ≤ d i x := by
    apply eventually_all.mpr
    intro i
    exact (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (Iio_mem_nhds (show 0 < d i x from i.property))).mono
      fun _ hi => le_of_lt hi
  obtain ⟨n,hn⟩ := h.exists
  exact ⟨(I,n), fun i hi => hn ⟨i, hi⟩, fun i hi => le_antisymm (le_of_not_gt hi) (hd i)⟩

theorem positive_palette [Finite ι] [IsProbabilityMeasure μ] (d : ι → X → ℝ)
    (hd : ∀ᵐ x ∂μ, ∀ i, 0 ≤ d i x) :
    ∃ I : Set ι, ∃ δ : ℝ, 0 < δ ∧ 0 < μ (palette d I δ) := by
  obtain ⟨p,hp⟩ := positive_piece (μ := μ) (A := univ) (by simp)
    (fun p : Set ι × ℕ => palette d p.1 (1 / (p.2 + 1 : ℝ)))
    (hd.mono fun x hx _ => palette_cover x hx)
  rw [univ_inter] at hp
  exact ⟨p.1, 1 / (p.2 + 1 : ℝ), by positivity, hp⟩

end Pythagorean.Reference

