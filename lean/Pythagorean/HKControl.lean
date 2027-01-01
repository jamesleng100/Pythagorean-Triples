import Pythagorean.HKFinite

/-!
# Every derivative is lower exactly when every fixed accuracy has a uniform modulus
-/

noncomputable section

namespace Pythagorean.Cube.Scale

open Filter Finset Sieve Concentration
open scoped Topology ComplexConjugate

variable {S : Scale}

variable {d : ℕ} {p : S.Ph}

theorem Character.control (hp : Character d p) (k : ℕ) :
    ∃ l : ℕ, ∀ᶠ i in S.U, derivative_test d k l (p i) := by
  by_contra hh
  let X (i : ℕ) := S.G i × (S.G i → ℂ)
  let P (j i : ℕ) (z : X i) := (∀ x, ‖z.2 x‖ ≤ 1) ∧ moment d z.2 ≤ testLevel j ∧
    testLevel k < ‖cmean (fun x => z.2 x * (↑(p i (x+z.1) / p i x) : ℂ))‖
  have hx (m : ℕ) : ∀ᶠ i in S.U, ∃ z : X i, ∀ j < m, P j i z := by
    filter_upwards [Ultrafilter.eventually_not.mpr (fun ht => hh ⟨m,ht⟩)] with i hi
    unfold derivative_test at hi
    push Not at hi
    obtain ⟨h,g,hg,hm,hl⟩ := hi
    refine ⟨(h,g),fun j hj => ⟨hg,hm.trans ?_,hl⟩⟩
    exact one_div_le_one_div_of_le (by positivity : (0:ℝ) < (j:ℝ)+1)
      (add_le_add_left (Nat.cast_le.mpr hj.le) 1)
  obtain ⟨z,hz⟩ := simultaneous P hx
  let g : S.Arr := fun i x => if ‖(z i).2 x‖ ≤ 1 then (z i).2 x else 0
  have hg : Disk g := by
    intro i x
    unfold g
    split
    · assumption
    simp
  have he (i : ℕ) (hi : ∀ x, ‖(z i).2 x‖ ≤ 1) : g i = (z i).2 :=
    funext fun x => if_pos (hi x)
  have hu : Null d g := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    obtain ⟨l,hl⟩ := testLevel_small hε
    filter_upwards [hz l] with i hi
    rw [dist_zero_right,Real.norm_eq_abs,abs_of_nonneg (moment_nn _ _),he i hi.1]
    exact hi.2.1.trans_lt hl
  let t : S.Vec := fun i => (z i).1
  have hm := hp t _ hg hu
  unfold Silent at hm
  obtain ⟨i,hi,ha⟩ := ((hz 0).and ((tendsto_zero_iff_norm_tendsto_zero.mp hm).eventually
    (gt_mem_nhds (testLevel_pos k)))).exists
  rw [Pi.mul_apply,he i hi.1] at ha
  exact ha.not_ge hi.2.2.le

theorem character_of_tests {a : ℕ → ℕ}
    (h : ∀ k, ∀ᶠ i in S.U, derivative_test d k (a k) (p i)) : Character d p := by
  intro t g hg hu
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨k,hk⟩ := testLevel_small hε
  filter_upwards [h k,Tendsto.eventually hu (gt_mem_nhds (testLevel_pos (a k)))] with i hi hm
  rw [dist_zero_right]
  exact (hi (t i) _ (hg i) hm.le).trans_lt hk

end Pythagorean.Cube.Scale
