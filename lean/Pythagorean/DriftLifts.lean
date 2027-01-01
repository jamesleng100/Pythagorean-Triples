import Pythagorean.SeparateCharacters

/-!
# Finitely many real lifts of a fixed torus point in a compact set
-/

noncomputable section

namespace Pythagorean.Drift

open CompactCharacters Set Metric

variable {I : Type} [Fintype I]

def reduction (V : I → ℝ) : UnitAddTorus I := fun i => wrap (V i)

theorem reduction_continuous : Continuous (reduction (I := I)) :=
  continuous_pi fun i => continuous_wrap.comp (continuous_apply i)

theorem lift_unique {V W : I → ℝ} (he : reduction V = reduction W) (hd : dist V W < 1) :
    V = W := by
  funext i
  have h : wrap (V i - W i) = 0 := by
    rw [map_sub,sub_eq_zero]
    exact congrFun he i
  obtain ⟨n,hn⟩ := (wrap_zero _).mp h
  have hh := (dist_le_pi_dist V W i).trans_lt hd
  rw [Real.dist_eq,← hn] at hh
  have h₀ : |n| < 1 := by exact_mod_cast hh
  have h₁ : n = 0 := by rw [abs_lt] at h₀; omega
  rw [h₁,Int.cast_zero] at hn
  exact sub_eq_zero.mp hn.symm

theorem finite_lifts {K : Set (I → ℝ)} (hk : IsCompact K) (x : UnitAddTorus I) :
    {V | V ∈ K ∧ reduction V = x}.Finite := by
  have hc : IsCompact {V | V ∈ K ∧ reduction V = x} :=
    hk.inter_right (isClosed_eq reduction_continuous continuous_const)
  apply hc.finite
  apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
  intro V hV
  refine ⟨ball V 1,isOpen_ball,?_⟩
  ext W
  rw [mem_inter_iff,mem_singleton_iff]
  constructor
  · rintro ⟨hd,hW⟩
    exact lift_unique (hW.2.trans hV.2.symm) hd
  rintro rfl
  exact ⟨mem_ball_self one_pos,hV⟩

end Pythagorean.Drift

