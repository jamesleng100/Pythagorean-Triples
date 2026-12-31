import Pythagorean.FixedSlope

/-!
# The mass of any finite set of slopes on a fixed grid tends to zero
-/

noncomputable section

namespace Pythagorean.Local

open Set Filter Commuting
open scoped Topology Classical

def level (p : Param) : ℂ := lhs (scalar ℂ square) p

theorem height_injective {p r : Param} (h : level p = level r) (hm : p.m = r.m) : p = r := by
  have he := square_law.separate_over (R := ℂ) h
  have ht : posNat p.first * posNat r.third = posNat r.first * posNat p.third :=
    div_eq_div_iff_mul_eq_mul.mp he
  rw [← posNat_mul p.first_pos r.third_pos,← posNat_mul r.first_pos p.third_pos] at ht
  have hq := congrArg Subtype.val ht
  rw [posNat_val (mul_pos p.first_pos r.third_pos),
    posNat_val (mul_pos r.first_pos p.third_pos)] at hq
  have h₁ : p.first*r.third = r.first*p.third := by exact_mod_cast hq
  unfold Param.first Param.third at h₁
  rw [← hm,mul_assoc (2*p.m),mul_assoc (2*p.m)] at h₁
  have h₂ := Nat.eq_of_mul_eq_mul_left (show 0 < 2*p.m by
    have := p.hn.trans p.hnm; positivity) h₁
  have h₃ : (p.n:ℤ)*((p.m:ℤ)^2+(r.n:ℤ)^2) = (r.n:ℤ)*((p.m:ℤ)^2+(p.n:ℤ)^2) := by
    exact_mod_cast h₂
  have h₄ : ((p.n:ℤ)-r.n)*((p.m:ℤ)^2-(p.n:ℤ)*r.n) = 0 := by linear_combination h₃
  have h₅ : (p.n:ℤ)*r.n < (p.m:ℤ)^2 := by
    exact_mod_cast (show p.n*r.n < p.m^2 by
      rw [sq]; exact Nat.mul_lt_mul_of_lt_of_lt p.hnm (r.hnm.trans_eq hm.symm))
  have hn : p.n = r.n := by
    exact_mod_cast (sub_eq_zero.mp ((mul_eq_zero.mp h₄).resolve_right
      (sub_ne_zero.mpr h₅.ne')))
  exact param_injective (Prod.ext hm hn)

theorem thin_bound {A : Set Param} (h : InjOn Param.m A) (N : ℕ) :
    ∑ p ∈ triangle N, A.indicator (fun _ => (1:ℝ)) p ≤ N := by
  have hc : ((triangle N).filter (· ∈ A)).card ≤ N := by
    have h₁ : Set.InjOn Param.m (↑((triangle N).filter (· ∈ A))) :=
      h.mono fun _ hp => (Finset.mem_filter.mp hp).2
    have h₂ : (Finset.image Param.m ((triangle N).filter (· ∈ A))) ⊆ Finset.Icc 1 N := by
      intro i hi
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hi
      exact Finset.mem_Icc.mpr ⟨p.hn.trans p.hnm,(mem_triangle p _).mp (Finset.mem_filter.mp hp).1⟩
    simpa only [Finset.card_image_of_injOn h₁,Nat.card_Icc,Nat.add_sub_cancel]
      using Finset.card_le_card h₂
  rw [show (∑ p ∈ triangle N, A.indicator (fun _ => (1:ℝ)) p) =
    ∑ _p ∈ (triangle N).filter (· ∈ A), (1:ℝ) by rw [Finset.sum_filter]; rfl]
  simpa using hc

theorem thin_rare {ι : Type} {u : ι → Weights} {F : Filter ι} {A : Set Param}
    (h : InjOn Param.m A) (hu : RespectsTriangles u F) : Rare u F A := by
  have hp (p) : 0 ≤ A.indicator (fun _ => (1:ℝ)) p := by
    by_cases hh : p ∈ A <;> simp [hh]
  apply hu _ hp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    tendsto_one_div_atTop_nhds_zero_nat ?_ ?_
  · filter_upwards with N
    exact div_nonneg (Finset.sum_nonneg fun _ _ => hp _) (sq_nonneg _)
  filter_upwards [eventually_ge_atTop 1] with N hn
  have hn' : (N:ℝ) ≠ 0 := by positivity
  apply (div_le_div_of_nonneg_right (thin_bound h N) (sq_nonneg _)).trans
  rw [sq,div_mul_eq_div_div,div_self hn']

theorem finite_levels {ι : Type} {u : ι → Weights} {F : Filter ι} {C : Set ℂ}
    (hc : C.Finite) (hu : RespectsTriangles u F) : Rare u F {p | level p ∈ C} := by
  have h := Rare.finiteUnion (s := hc.toFinset) (E := fun z => {p | level p = z})
    (fun _ _ => thin_rare (fun _ hp _ hq hm => height_injective
      ((show level _ = _ from hp).trans (Eq.symm hq)) hm) hu)
  exact h.mono (fun p hp => mem_iUnion₂.mpr ⟨_,hc.mem_toFinset.mpr hp,rfl⟩)

end Pythagorean.Local

