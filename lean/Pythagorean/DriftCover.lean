import Pythagorean.DriftAsymptotic
import Pythagorean.DriftWindow

/-!
# A finite set of rectangles controls the mass of any supported continuous test
-/

noncomputable section

namespace Pythagorean.Drift

open Gaussian Principal Filter Finset
open scoped Topology Classical

def Cover (L : Eight → Lattice) (δ : ℝ) (U : Set ℝ) :=
  ∃ (J : Type) (_ : Fintype J) (R : J → ℕ → Rect),
    ∀ᶠ N : ℕ in atTop,
      (∑ j, (((R j N).cut L N).card:ℝ)) ≤ δ * scale N ∧
      ∀ z ∈ sample L N, 0 < (z.1:ℝ) → ray z ∈ U → ∃ j, z ∈ (R j N).cut L N

namespace Cover

variable {L : Eight → Lattice} {δ η : ℝ} {U V : Set ℝ}

theorem empty (L : Eight → Lattice) (h : 0 ≤ δ) : Cover L δ ∅ := by
  refine ⟨Empty,inferInstance,fun j => j.elim,?_⟩
  filter_upwards with N
  simpa using mul_nonneg h (scale_pos N).le

theorem union (h : Cover L δ U) (h' : Cover L η V) : Cover L (δ+η) (U ∪ V) := by
  obtain ⟨I,hI,R,h⟩ := h
  obtain ⟨J,hJ,S,h'⟩ := h'
  refine ⟨I ⊕ J,inferInstance,Sum.elim R S,?_⟩
  filter_upwards [h,h'] with N hn hm
  constructor
  · rw [Fintype.sum_sum_type,add_mul]
    exact add_le_add hn.1 hm.1
  intro z hz hp hu
  rcases hu with hu|hu
  · obtain ⟨i,hi⟩ := hn.2 z hz hp hu
    exact ⟨.inl i,hi⟩
  obtain ⟨j,hj⟩ := hm.2 z hz hp hu
  exact ⟨.inr j,hj⟩

theorem weighted {J : Type} [Fintype J] {s : Finset Lattice} {A : Lattice → Prop}
    (E : J → Finset Lattice) (f : Lattice → ℝ) (hf : ∀ z, 0 ≤ f z)
    (h : ∀ z ∈ s, A z → 0 < f z → ∃ j, z ∈ E j) :
    (∑ z ∈ s.filter A, f z) ≤ ∑ j, ∑ z ∈ E j, f z := by
  let t := s.filter A
  let g := fun j z => if z ∈ E j then f z else 0
  have hg (j z) : 0 ≤ g j z := by unfold g; split <;> [exact hf _; exact le_rfl]
  calc
    _ ≤ ∑ z ∈ t, ∑ j, g j z := by
      refine sum_le_sum fun z hz => ?_
      rcases (hf z).eq_or_lt with he|hp
      · rw [← he]; exact sum_nonneg fun j _ => hg j z
      obtain ⟨j,hj⟩ := h z (mem_filter.mp hz).1 (mem_filter.mp hz).2 hp
      exact le_trans (by simp [g,hj] : f z ≤ g j z)
        (single_le_sum (fun i _ => hg i z) (mem_univ j))
    _ ≤ _ := by
      rw [sum_comm]
      refine sum_le_sum fun j _ => ?_
      unfold g
      rw [← sum_filter]
      exact sum_le_sum_of_subset_of_nonneg (fun z hz => (mem_filter.mp hz).2) fun z _ _ => hf z

theorem estimate {ι I : Type} [Fintype I] {P : Ultrafilter ι} {N : ι → ℕ}
    {X : ι → Lattice → UnitAddTorus I} {A : ι → Lattice → Prop}
    (hu : Cover L δ U) (ht : Tendsto N P atTop)
    (hr : ∀ R f, Tests P N L R X f)
    (F : C(UnitAddTorus I,ℝ)) (hf : ∀ x, 0 ≤ F x)
    (hc : ∀ᶠ k in (P : Filter ι), ∀ z ∈ sample L (N k), A k z →
      0 < F (X k z) → 0 < (z.1:ℝ) ∧ ray z ∈ U) :
    Below P N (fun k => ∑ z ∈ (sample L (N k)).filter (A k), F (X k z))
      (fun k => δ * scale (N k) * Below.average (sample L (N k)) (fun z => F (X k z))) := by
  obtain ⟨J,hJ,R,h⟩ := hu
  have hh := Below.sum univ fun j : J => fun _ =>
    Below.rectangles (fun k => R j (N k)) F (hr _)
  refine hh.mono ?_ ?_
  · filter_upwards [hc,ht.eventually h] with k hk hn
    refine weighted (fun j => (R j (N k)).cut L (N k)) (fun z => F (X k z))
      (fun _ => hf _) (fun z hz ha hp => ?_)
    obtain ⟨hx,hy⟩ := hk z hz ha hp
    exact hn.2 z hz hx hy
  filter_upwards [ht.eventually h] with k hk
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right hk.1 (Below.average_nonneg _ (fun _ => hf _))

end Cover

end Pythagorean.Drift

