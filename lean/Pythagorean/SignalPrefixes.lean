import Pythagorean.SignalIntervals

/-!
# Uniformity in the endpoints of interval tests
-/

noncomputable section

namespace Pythagorean.Signal

open Filter Finset Pythagorean.Cube
open scoped Topology

variable {ι : Type} {d : PrimeScale.Data ι Circle}

theorem prefix_unif {v : ι → ℕ → ℂ} (hv : ∀ i n, ‖v i n‖ ≤ 2)
    (hz : ∀ r : ℝ, 0 ≤ r → Tendsto (fun i => partialSum (v i) ⌊r*d.N i⌋₊ / (d.N i:ℂ))
      d.P (𝓝 0)) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in (d.P : Filter ι), ∀ m ≤ ⌊d.N i⌋₊, ‖partialSum (v i) m‖ < ε*d.N i := by
  choose m hm hx using fun i => exists_max_image (range (⌊d.N i⌋₊+1))
    (fun n => ‖partialSum (v i) n‖) (by simp)
  let y := fun i => (m i:ℝ) / d.N i
  have hh (i) : y i ∈ Set.Icc (0:ℝ) 1 := by
    have hp := d.positive i
    refine ⟨div_nonneg (Nat.cast_nonneg _) hp.le,(div_le_one hp).mpr ?_⟩
    exact (Nat.cast_le.mpr (Nat.le_of_lt_succ (mem_range.mp (hm i)))).trans (Nat.floor_le hp.le)
  obtain ⟨r,hr,ht⟩ := (show IsCompact (Set.Icc (0:ℝ) 1) from isCompact_Icc).ultrafilter_le_nhds
    (d.P.map y) (le_principal_iff.mpr (show ∀ᶠ i in (d.P : Filter ι), y i ∈ Set.Icc (0:ℝ) 1
      from Eventually.of_forall hh))
  have hl := partial_ratio hv hz (m := m) hr.1 ht
  filter_upwards [Metric.tendsto_nhds.mp hl ε he] with i hi
  intro n hn
  rw [dist_zero_right,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (d.positive i),
    div_lt_iff₀ (d.positive i)] at hi
  exact (hx i n (mem_range.mpr (Nat.lt_succ_of_le hn))).trans_lt hi

theorem bounds_of_zero {v : ι → ℕ → ℂ} (hv : ∀ i n, ‖v i n‖ ≤ 2)
    (hz : ∀ t : ℝ, Tendsto (fun i => average (d.length t i) (v i)) d.P (𝓝 0))
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in (d.P : Filter ι), ∀ m ≤ ⌊d.N i⌋₊, ‖partialSum (v i) m‖ < ε*d.N i := by
  refine prefix_unif hv (d := d) ?_ he
  intro r hr
  rcases eq_or_lt_of_le hr with h|h
  · subst r
    simp [partialSum]
  have ht := (hz (Real.log r)).const_mul (r:ℂ)
  rw [mul_zero] at ht
  refine ht.congr' (Eventually.of_forall fun i => ?_)
  simp only [average,PrimeScale.Data.length,Real.exp_log h,PrimeScale.interval,
    Complex.ofReal_mul,partialSum]
  have h' : (r:ℂ) ≠ 0 := by exact_mod_cast h.ne'
  rw [← mul_div_assoc,mul_div_mul_left _ _ h']

end Pythagorean.Signal

