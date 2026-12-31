import Pythagorean.CubeStructure

/-!
# Uniform control of subintervals from the ordinary mean
-/

noncomputable section

namespace Pythagorean.Cube

open Finset Filter
open scoped Topology Classical

def partialSum (f : ℕ → ℂ) (N : ℕ) := ∑ n ∈ Icc 1 N, f n

def byResidue (χ : D →* Circle) (Q a n : ℕ) : ℂ :=
  if n % Q = a then phaseAt χ n else 0

theorem tag_prefix (N b k : ℕ) :
    ∃ m, m ≤ N ∧ (Icc 1 N).filter (fun n => tag N b n < k) = Icc 1 m := by
  let s := (Icc 1 N).filter (fun n => tag N b n < k)
  by_cases hs : s.Nonempty
  · have hm := mem_filter.mp (s.max'_mem hs)
    have hn := (mem_Icc.mp hm.1).2
    refine ⟨s.max' hs,hn,?_⟩
    ext n
    constructor
    · intro h
      exact mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp h).1).1,le_max' s n h⟩
    intro h
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp h
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨h₁,h₂.trans hn⟩,
      lt_of_le_of_lt (Nat.div_le_div_right (Nat.mul_le_mul_right b h₂)) hm.2⟩
  exact ⟨0,Nat.zero_le _,(not_nonempty_iff_eq_empty.mp hs).trans (by simp)⟩

theorem chunk_sum {N Q b : ℕ} (r : Cells Q b) (f : ℕ → ℂ) :
    ∃ m l, m ≤ N ∧ l ≤ N ∧
      (∑ n ∈ chunk N Q b r, f n) =
        partialSum (fun n => if n%Q = r.1.val then f n else 0) m -
        partialSum (fun n => if n%Q = r.1.val then f n else 0) l := by
  obtain ⟨m,hm,he⟩ := tag_prefix N b (r.2.val+1)
  obtain ⟨l,hl,he'⟩ := tag_prefix N b r.2.val
  refine ⟨m,l,hm,hl,?_⟩
  rw [chunk,partialSum,partialSum,← he,← he',sum_filter,sum_filter,sum_filter,← sum_sub_distrib]
  refine sum_congr rfl fun n _ => ?_
  by_cases h : n % Q = r.1.val
  · rcases lt_trichotomy (tag N b n) r.2.val with ht|ht|ht
    · simp [h,ht,ht.ne,ht.trans (Nat.lt_succ_self _)]
    · simp [h,ht]
    simp [h,ht.ne',ht.not_gt,Nat.not_lt.mpr ht]
  simp [h]

theorem chunk_difference {N Q b : ℕ} (r : Cells Q b) (χ : D →* Circle) :
    ∃ m l, m ≤ N ∧ l ≤ N ∧
      (∑ n ∈ chunk N Q b r, phaseAt χ n) =
        partialSum (byResidue χ Q r.1.val) m - partialSum (byResidue χ Q r.1.val) l :=
  chunk_sum r (phaseAt χ)

theorem prefix_small {f : ℕ → ℂ}
    (h : Tendsto (fun n : ℕ => partialSum f n / (n:ℂ)) atTop (𝓝 0))
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ m ≤ N, ‖partialSum f m‖ < ε*N := by
  obtain ⟨k,hk⟩ := eventually_atTop.mp (h.eventually (Metric.ball_mem_nhds _ he))
  let B := ∑ m ∈ range (k+1), ‖partialSum f m‖
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_gt_atTop (B / ε))] with N hn
  intro m hm
  by_cases hmk : k < m
  · have hs := hk m hmk.le
    rw [dist_zero_right,norm_div,Complex.norm_natCast] at hs
    exact ((div_lt_iff₀ (by exact_mod_cast (by omega : 0 < m) : (0:ℝ) < m)).mp hs).trans_le
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hm) he.le)
  have hb : ‖partialSum f m‖ ≤ B := single_le_sum (f := fun i => ‖partialSum f i‖)
    (fun i _ => norm_nonneg _) (mem_range.mpr (by omega : m < k+1))
  exact hb.trans_lt ((div_lt_iff₀' he).mp hn)

end Pythagorean.Cube

