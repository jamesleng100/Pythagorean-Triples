import Pythagorean.LocalBoundary

/-!
# Equidistribution of the lattice residue in the sampled polygon
-/

noncomputable section

namespace Pythagorean.Residues

open Gaussian Principal Finset Pythagorean.Cube Filter
open scoped Classical Topology

variable {N Q : ℕ} {L : Eight → Lattice}

def mass (L : Eight → Lattice) (r : Plane Q) (N : ℕ) :=
  ((points L r N).card : ℝ) / scale N

theorem mass_sub (hL : Separate L) (r s : Plane Q) (N : ℕ) :
    mass L r N - mass L s N ≤
      (2*(cost L (back (s-r)) : ℝ)) * (1/((N:ℝ)+1)) := by
  rw [mass,mass,← sub_div,div_le_iff₀ (scale_pos _),scale]
  let C := cost L (back (s-r))
  have hh : ((points L r N).card : ℝ) ≤ (points L s N).card + (C:ℝ)*(2*N+1) := by
    exact_mod_cast compare_points hL r s N
  rw [sub_le_iff_le_add,add_comm]
  refine hh.trans (add_le_add le_rfl ?_)
  change (C:ℝ) * (2*N+1) ≤ 2*C * (1/((N:ℝ)+1)) * ((N:ℝ)+1)^2
  calc
    _ ≤ C * (2*((N:ℝ)+1)) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = _ := by field_simp

theorem mass_diff (hL : Separate L) (r s : Plane Q) :
    Tendsto (fun N => mass L r N - mass L s N) atTop (𝓝 0) := by
  have ht (a b : Plane Q) := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul
    (2*(cost L (back (b-a)) : ℝ))
  have h₁ := (ht s r).neg
  have h₂ := ht r s
  simp only [mul_zero,neg_zero] at h₁ h₂
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h₁ h₂ (fun N => ?_) (mass_sub hL r s)
  simpa only [neg_sub] using neg_le_neg (mass_sub hL s r N)

theorem sum_classes {X A : Type} [AddCommMonoid A] {I : Type} [Fintype I]
    [DecidableEq I] (s : Finset X) (π : X → I) (g : X → A) :
    ∑ i, ∑ x ∈ s.filter (fun x => π x = i), g x = ∑ x ∈ s, g x := by
  simp only [sum_filter]
  rw [sum_comm]
  simp

variable [NeZero Q]

theorem sum_mass (L : Eight → Lattice) (N : ℕ) :
    ∑ r : Plane Q, mass L r N = ((sample L N).card : ℝ) / scale N := by
  simp only [mass,← sum_div]
  congr 1
  simpa [points] using sum_classes (sample L N) (reduce Q) (fun _ => (1:ℝ))

theorem small_mass (hL : Separate L) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ r : Plane Q,
      mass L r N ≤ (4+ε) / Fintype.card (Plane Q) := by
  refine eventually_all.mpr fun r => ?_
  have ht := tendsto_finsetSum univ (fun s : Plane Q => fun _ => mass_diff hL r s)
  simp only [sum_const_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds he)] with N hN
  change ∑ s : Plane Q, (mass L r N - mass L s N) < ε at hN
  rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,sum_mass] at hN
  have hb := (div_le_iff₀ (scale_pos _)).mpr (region_card L N)
  rw [le_div_iff₀ (by positivity : 0 < (Fintype.card (Plane Q) : ℝ)),mul_comm]
  linarith

end Pythagorean.Residues

