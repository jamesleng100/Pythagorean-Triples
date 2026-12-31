import Pythagorean.ScaleIterate
import Pythagorean.ScaleSupport

/-!
# Atom masses are constant in the logarithmic scale

For every positive threshold there are only finitely many possible
masses above that threshold at all later scales. Continuity rules
out a change for any fixed moving label.
-/

noncomputable section

namespace Pythagorean.PrimeScale.Data

open Set

variable {ι G : Type} [CommGroup G] (d : Data ι G) {ε : ℝ}

theorem finite_above (u : ℝ) (he : 0 < ε) :
    ∃ B : Set ℝ, B.Finite ∧ ∀ v, ε ≤ d.atom u v → d.atom u v ∈ B := by
  obtain ⟨s,hs⟩ := d.cover_masses u he
  refine ⟨_,s.finite_toSet.image (d.atom u),?_⟩
  intro v hv
  obtain ⟨w,hw,hh⟩ := hs v hv
  exact ⟨w,hw,(d.atom_congr hh u).symm⟩

theorem later_masses (u : ℝ) (he : 0 < ε) :
    ∃ B : Set ℝ, B.Finite ∧ ∀ t : ℝ, u ≤ t → ∀ v, ε ≤ d.atom t v → d.atom t v ∈ B := by
  obtain ⟨B,hB,h⟩ := d.finite_above u (half_pos he)
  refine ⟨B,hB,?_⟩
  intro t ht v hv
  rw [← hB.isClosed.closure_eq,Metric.mem_closure_iff]
  intro δ hδ
  obtain ⟨z,hz⟩ := d.approximate ht v (half_pos (lt_min he hδ))
  have hu : ε/2 ≤ d.atom u z := by
    linarith [le_abs_self (d.atom t v - d.atom u z),min_le_left ε δ]
  refine ⟨_,h z hu,?_⟩
  rw [Real.dist_eq]
  linarith [min_le_right ε δ]

theorem constant_mass (u t : ℝ) (v : ι → G) : d.atom u v = d.atom t v := by
  have hh {a b : ℝ} (h : a ≤ b) : d.atom a v = d.atom b v := by
    have hn {x y : ℝ} (hx : 0 ≤ x)
        (hc : Icc x y ⊆ (fun r => d.atom r v) '' Icc a b) : ¬ x < y := by
      intro hy
      let z := (x+y)/2
      have hz : 0 < z := by unfold z; linarith
      obtain ⟨B,hB,h'⟩ := d.later_masses a hz
      apply (Set.Icc_infinite (show z < y by unfold z; linarith))
      apply hB.subset
      intro c hv
      obtain ⟨r,hr,rfl⟩ := hc ⟨(show x ≤ z by unfold z; linarith).trans hv.1,hv.2⟩
      exact h' r hr.1 v hv.1
    exact le_antisymm
      (le_of_not_gt (hn (d.bounds b v).1
        (intermediate_value_Icc' h (d.continuous_atom v).continuousOn)))
      (le_of_not_gt (hn (d.bounds a v).1
        (intermediate_value_Icc h (d.continuous_atom v).continuousOn)))
  exact (le_total u t).elim hh (fun h => (hh h).symm)

end Pythagorean.PrimeScale.Data

