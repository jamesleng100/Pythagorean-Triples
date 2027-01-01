import Pythagorean.FHRowGram

/-!
# Simultaneous control of a sample taken at many different lengths
-/

noncomputable section

namespace Pythagorean.Cube.FH

open Filter Finset Sieve Concentration
open scoped Topology ComplexConjugate

open PrimeScale

namespace Sampling

variable {ι : Type} {I : Finset ι} {B K D : ℕ} {f : ℕ → ℂ} {δ : ℝ}
variable {N : ι → ℕ} {v : ι → ℕ → ℂ}

def Valid (K N D r : ℕ) : Prop :=
  0 < r ∧ r.Coprime K.factorial ∧ D*r ≤ N ∧ N < (D+1)*r

def Separated (I : Finset ι) (B K : ℕ) (δ : ℝ) (N : ι → ℕ) (v : ι → ℕ → ℂ) : Prop :=
  ∀ D : ℕ, 0 < D → B ≤ D → D < K → ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
    ∀ r t : ℕ, Valid K (N i) D r → Valid K (N j) D t →
      ‖inner D (fun d => v i (r*d)) (fun d => v j (t*d))‖ ≤ δ

def column (v : ℕ → ℂ) (r d : ℕ) := if r = 0 then 0 else v (r*d)

theorem valid_probe (D r : ℕ) (f v : ℕ → ℂ) :
    probe D r f v = part D D (fun d => f d * column v r d) := by
  by_cases h : r = 0 <;> simp [probe,row,part,column,h]

theorem probe_sum (hD : 0 < D) (hl : B ≤ D) (hu : D < K)
    (hf : Multiplicative f) (hv : ∀ i ∈ I, ∀ n, ‖v i n‖ ≤ 2)
    (he : 0 < δ) (ht : 8 ≤ I.card * δ^2) (hc : Separated I B K (δ^2/2) N v)
    (R : ι → ℕ) (hr : ∀ i, Eligible K (N i) D (R i)) :
    (∑ i ∈ I, ‖probe D (R i) f (v i)‖) ≤ I.card * δ := by
  simp_rw [valid_probe]
  apply row_sum hD hf _ he ht
  · intro i hi j hj hij
    by_cases h : R i = 0
    · simp [inner,column,h,part]
      positivity
    by_cases h' : R j = 0
    · simp [inner,column,h',part]
      positivity
    simp only [inner,part,column,if_neg h,if_neg h']
    exact hc D hD hl hu i hi j hj hij _ _ (eligible_approx (hr i) hu h)
      (eligible_approx (hr j) hu h')
  intro i hi d
  unfold column
  split
  · simp
  exact hv i hi _

theorem budget_error (B K : ℕ) :
    ∑ D ∈ Icc 1 K, (if D ∈ insert K (range B) then budget K D else 0) ≤
      ((B:ℝ)+1) * (2*proportion K) := by
  rw [← sum_filter]
  refine (sum_le_sum (fun D hD => budget_small (K := K) (mem_Icc.mp (mem_filter.mp hD).1).1)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  have hc : ((Icc 1 K).filter fun D => D ∈ insert K (range B)).card ≤ B+1 :=
    (card_le_card (fun _ hd => (mem_filter.mp hd).2)).trans
      ((card_insert_le _ _).trans_eq (by rw [card_range]))
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc)
    (mul_nonneg zero_le_two (proportion_nn _))

theorem short_sample (B : ℕ) (he : 0 < δ) (I : Finset ι) (ht : 8 ≤ I.card * δ^2) :
    ∀ᶠ K in atTop, ∀ᶠ L : ℕ in atTop, ∀ N : ι → ℕ, (∀ i ∈ I, L ≤ N i) →
      ∀ v : ι → ℕ → ℂ, (∀ i ∈ I, ∀ n, ‖v i n‖ ≤ 2) →
        Separated I B K (δ^2/2) N v → ∀ f : ℕ → ℂ, Multiplicative f →
        (∑ i ∈ I, ‖sampled K (N i) (fun n => f n * v i n)‖) ≤ 5 * I.card * δ := by
  have h := proportion_small.const_mul (4*((B:ℝ)+1))
  rw [mul_zero] at h
  filter_upwards [eventually_gt_atTop 1,h.eventually (gt_mem_nhds he)] with K hk hs
  obtain ⟨L₀,hL⟩ := eventually_atTop.mp (envelope hk)
  filter_upwards [eventually_ge_atTop L₀] with L hl
  intro N hn v hv hc f hf
  have hrow (i : ι) : ∃ R : ℕ → ℕ, (∀ D, Eligible K (N i) D (R D)) ∧
      (i ∈ I → ‖sampled K (N i) (fun n => f n*v i n)‖ ≤
        ∑ D ∈ Icc 1 K, budget K D * ‖probe D (R D) f (v i)‖) := by
    by_cases hi : i ∈ I
    · obtain ⟨R,hr,h'⟩ := hL _ (hl.trans (hn i hi)) f hf (v i)
      exact ⟨R,hr,fun _ => h'⟩
    exact ⟨fun _ => 0,fun _ => Or.inl rfl,fun h' => (hi h').elim⟩
  choose R hr hh using hrow
  refine (sum_le_sum (s := I) (fun i hi => hh i hi)).trans ?_
  rw [sum_comm]
  have hb (D : ℕ) (hd : D ∈ Icc 1 K) :
      (∑ i ∈ I, budget K D * ‖probe D (R i D) f (v i)‖) ≤
        budget K D * (I.card * δ) +
          (if D ∈ insert K (range B) then budget K D else 0) * (I.card * 2) := by
    rw [← mul_sum]
    by_cases hD : D ∈ insert K (range B)
    · rw [if_pos hD]
      refine le_add_of_nonneg_of_le (mul_nonneg (budget_nn _ _) (by positivity))
        (mul_le_mul_of_nonneg_left ?_ (budget_nn _ _))
      exact (sum_le_sum (s := I) (fun i hi => probe_bound (mem_Icc.mp hd).1 (R i D) hf
        (hv i hi))).trans_eq (by rw [sum_const,nsmul_eq_mul])
    rw [if_neg hD,zero_mul,add_zero]
    simp only [mem_insert,mem_range] at hD
    obtain ⟨ha,hb⟩ := mem_Icc.mp hd
    exact mul_le_mul_of_nonneg_left (probe_sum ha (by omega) (by omega) hf hv he ht hc
      (fun i => R i D) (fun i => hr i D)) (budget_nn _ _)
  refine (sum_le_sum hb).trans ?_
  rw [sum_add_distrib,← sum_mul,← sum_mul]
  have h₁ := mul_le_mul_of_nonneg_right (budget_sum K)
    (by positivity : 0 ≤ (I.card:ℝ)*δ)
  have h₂ := mul_le_mul_of_nonneg_right (budget_error B K)
    (by positivity : 0 ≤ (I.card:ℝ)*2)
  have h₃ := mul_le_mul_of_nonneg_right hs.le (Nat.cast_nonneg (α := ℝ) I.card)
  linarith only [h₁,h₂,h₃]

end Sampling

end Pythagorean.Cube.FH
