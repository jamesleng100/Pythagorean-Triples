import Pythagorean.HKMoment

/-!
# Sampling a large derivative while a nonnegative error tends to zero
-/

noncomputable section

namespace Pythagorean.Cube.Scale

open Filter Finset Sieve Concentration
open scoped Topology ComplexConjugate

variable {S : Scale}

variable {ι : Type} {U : Ultrafilter ι}

theorem persistent {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i)
    (h : ¬ Tendsto a U (𝓝 0)) : ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ i in U, ε ≤ a i := by
  by_contra! hh
  apply h
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [Ultrafilter.eventually_not.mpr (hh ε he)] with i hi
  rwa [dist_zero_right,Real.norm_eq_abs,abs_of_nonneg (ha _),← not_le]

variable {X : Type} [Fintype X] [Nonempty X]

theorem extreme (f : X → ℝ) : ∃ x, avg f ≤ f x := by
  obtain ⟨x,hx,hm⟩ := exists_max_image univ f univ_nonempty
  exact ⟨x,avg_le fun y => hm y (mem_univ y)⟩

theorem choose_small {a b : X → ℝ} (ha : ∀ x, 0 ≤ a x) (hb : ∀ x, b x ≤ 1)
    {ε t : ℝ} (he : 0 < ε) (ht : 0 < t) (h : ε ≤ avg b) :
    ∃ x, a x ≤ (avg a + t)/(ε/2) ∧ ε/2 ≤ b x := by
  let r := avg a + t
  have hp : 0 < r := add_pos_of_nonneg_of_pos (avg_nonneg ha) ht
  obtain ⟨x,hx⟩ := extreme (fun x => r * b x - (ε/2)*a x)
  rw [avg_sub,avg_mul,avg_mul] at hx
  have hr : avg a ≤ r := le_add_of_nonneg_right ht.le
  have hg : r*(ε/2) ≤ r*b x - ε/2*a x := by
    linarith only [hx,mul_le_mul_of_nonneg_left h hp.le,
      mul_le_mul_of_nonneg_left hr he.le]
  refine ⟨x,(le_div_iff₀ (half_pos he)).mpr ?_,le_of_mul_le_mul_left ?_ hp⟩
  · change a x * (ε/2) ≤ r
    linarith only [hg,mul_le_mul_of_nonneg_left (hb x) hp.le,mul_pos hp he]
  exact hg.trans (sub_le_self _ (mul_nonneg (half_pos he).le (ha _)))

theorem pass_mean {X : ℕ → Type} [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)]
    (a b : (i : ℕ) → X i → ℝ) (ha : ∀ i x, 0 ≤ a i x)
    (hb : ∀ i x, 0 ≤ b i x) (hu : ∀ i x, b i x ≤ 1)
    (hz : Tendsto (fun i => avg (a i)) S.U (𝓝 0))
    (hp : ∀ x : (i : ℕ) → X i, Tendsto (fun i => a i (x i)) S.U (𝓝 0) →
      Tendsto (fun i => b i (x i)) S.U (𝓝 0)) :
    Tendsto (fun i => avg (b i)) S.U (𝓝 0) := by
  classical
  by_contra hn
  obtain ⟨ε,he,he'⟩ := persistent (fun i => avg_nonneg (hb i)) hn
  have h (i : ℕ) : ∃ x : X i, ε ≤ avg (b i) →
      a i x ≤ (avg (a i) + 1/((i:ℝ)+1))/(ε/2) ∧ ε/2 ≤ b i x := by
    by_cases hi : ε ≤ avg (b i)
    · obtain ⟨x,hx⟩ := choose_small (ha i) (hu i) he (by positivity : 0 < 1/((i:ℝ)+1)) hi
      exact ⟨x,fun _ => hx⟩
    exact ⟨Classical.arbitrary _,fun h' => (hi h').elim⟩
  choose x hx using h
  have ht := (hz.add (tendsto_one_div_add_atTop_nhds_zero_nat.mono_left S.free)).div_const (ε/2)
  rw [zero_add,zero_div] at ht
  have hh := hp x (squeeze_zero' (Eventually.of_forall fun i => ha i (x i))
    (he'.mono fun i hi => (hx i hi).1) ht)
  obtain ⟨i,hi,hb'⟩ := (he'.and (hh.eventually (gt_mem_nhds (half_pos he)))).exists
  exact hb'.not_ge (hx i hi).2

end Pythagorean.Cube.Scale

