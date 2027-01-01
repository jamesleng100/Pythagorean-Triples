import Pythagorean.FHShortRows

/-!
# A comparison theorem for correlations at different lengths
-/

noncomputable section

namespace Pythagorean.Cube.FH

open Filter Finset Sieve Concentration
open scoped Topology ComplexConjugate

open PrimeScale

namespace Sampling

theorem enough {δ : ℝ} (he : 0 < δ) : ∃ j : ℕ, 0 < j ∧ 8 ≤ j * δ^2 := by
  obtain ⟨j,hj⟩ := exists_nat_gt (8/δ^2)
  rw [div_lt_iff₀ (by positivity : 0 < δ^2)] at hj
  exact ⟨j,Nat.pos_of_ne_zero fun e => by norm_num [e] at hj,hj.le⟩

/-- The tests may live on entirely different prefixes. After restriction to
short dilates in a common length range they must be pairwise almost orthogonal. -/
theorem common {ι : Type} (I : Finset ι) {δ : ℝ} (he : 0 < δ)
    (ht : 8 ≤ I.card * δ^2) (B : ℕ) :
    ∃ L : ℕ, 0 < L ∧ ∀ N : ι → ℕ, (∀ i ∈ I, L ≤ N i) →
      ∀ v : ι → ℕ → ℂ, (∀ i ∈ I, ∀ n, ‖v i n‖ ≤ 2) →
        (∀ K, B ≤ K → Separated I B K (δ^2/2) N v) →
          ∀ f : ℕ → ℂ, Multiplicative f →
          (∑ i ∈ I, ‖part (N i) (N i) (fun n => f n * v i n)‖) ≤ 108 * I.card * δ := by
  obtain ⟨b,hb⟩ := eventually_atTop.mp (short_sample B he I ht)
  obtain ⟨j,hj,h⟩ := enough he
  obtain ⟨S,hs,hk,hg⟩ := samples (max B b) j
  have hp : (0:ℝ) < S.card := by rw [hs]; positivity
  have hr : Real.sqrt (8*S.card) ≤ S.card * δ := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity,?_⟩
    rw [hs]
    nlinarith only [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α := ℝ) j)]
  obtain ⟨L₁,h₁⟩ := eventually_atTop.mp (sample_test hg (fun K hK => (hk K hK).2))
  obtain ⟨L,hL,hl,h'⟩ := ((eventually_gt_atTop 0).and ((eventually_ge_atTop L₁).and
    (eventually_all.mpr (fun K : S => hb K.val
      (le_trans (le_max_right _ _) (hk _ K.property).1))))).exists
  refine ⟨L,hL,?_⟩
  intro N hn v hv hc f hf
  have h₂ (i) (hi : i ∈ I) : (S.card:ℝ)/18 * ‖part (N i) (N i) (fun n => f n*v i n)‖ ≤
      S.card * δ + ∑ K ∈ S, ‖sampled K (N i) (fun n => f n*v i n)‖ := by
    refine (h₁ (N i) (hl.trans (hn i hi)) (fun n => f n*v i n) ?_).trans
      (add_le_add hr le_rfl)
    intro n hn'
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hf.disk n hn')).trans (hv i hi n)
  have h₃ (K) (hK : K ∈ S) :
      ∑ i ∈ I, ‖sampled K (N i) (fun n => f n * v i n)‖ ≤ 5 * I.card * δ :=
    h' ⟨K,hK⟩ N hn v hv (hc K ((le_max_left _ _).trans (hk K hK).1)) f hf
  have ha := sum_le_sum h₂
  have hx := sum_le_sum h₃
  rw [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,sum_comm] at ha
  rw [sum_const,nsmul_eq_mul] at hx
  apply le_of_mul_le_mul_left _ hp
  linarith only [ha,hx]

end Sampling

end Pythagorean.Cube.FH
