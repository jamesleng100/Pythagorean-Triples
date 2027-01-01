import Pythagorean.DriftPartition
import Pythagorean.DriftCover

/-!
# Combining the local bounds without a factor for the number of patches
-/

noncomputable section

namespace Pythagorean.Drift

open Gaussian Principal Bands Finset Filter
open scoped Topology Classical

variable {ι I : Type} [Fintype I] {P : Ultrafilter ι} {N : ι → ℕ}
  {L : Eight → Lattice} {δ : ℝ} {X : ι → Lattice → UnitAddTorus I}
  {A : ι → Lattice → Prop}

theorem partition_bound (hδ : 0 < δ)
    (s : Finset (UnitAddTorus I)) (f : UnitAddTorus I → C(UnitAddTorus I,ℝ))
    (hf : ∀ y, ∑ x ∈ s, f x y = 1)
    (h : ∀ x ∈ s, Below P N (fun k => ∑ z ∈ (sample L (N k)).filter (A k), f x (X k z))
      (fun k => δ * scale (N k) * Below.average (sample L (N k)) (fun z => f x (X k z)))) :
    Below P N (fun k => hits (sample L (N k)) (A k)) (fun k => δ * scale (N k)) := by
  have hh := Below.sum s h
  refine hh.mono ?_ ?_
  · filter_upwards with k
    rw [sum_comm]
    simp only [hf,sum_const,nsmul_eq_mul,mul_one,hits,le_refl]
  filter_upwards with k
  rw [← mul_sum]
  simp only [Below.average,← sum_div]
  rw [sum_comm]
  simp only [hf,sum_const,nsmul_eq_mul,mul_one]
  exact mul_le_of_le_one_right (mul_pos hδ (scale_pos _)).le
    (div_le_one_of_le₀ le_rfl (Nat.cast_nonneg _))

theorem local_to_global (hδ : 0 < δ) (ht : Tendsto N P atTop)
    (hr : ∀ R f, Tests P N L R X f)
    (hl : ∀ x, ∃ (O : Set ℝ) (r : ℝ), Cover L δ O ∧ 0 < r ∧
      ∀ᶠ k in (P : Filter ι), ∀ z ∈ sample L (N k), A k z →
        dist (X k z) x < r → 0 < (z.1:ℝ) ∧ ray z ∈ O) :
    Below P N (fun k => hits (sample L (N k)) (A k)) (fun k => δ * scale (N k)) := by
  choose O r hc hp hh using hl
  obtain ⟨s,f,hf,hf',hs⟩ := local_weights hp
  refine partition_bound (X := X) hδ s f hs fun x _ => ?_
  refine (hc x).estimate ht hr (f x) (hf x) ?_
  filter_upwards [hh x] with k hk
  exact fun z hz ha h => hk z hz ha (hf' x _ h)

end Pythagorean.Drift

